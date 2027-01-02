//! ES|QL: an aggregate with a filter or of a constant, the names that `STATS` gives twice, and
//! what two literals say of each other.

use opentide_lower::esql::{Context, lower};

/// The module of a query that is lowered without giving up, and the text of what it left out.
fn lowered(query: &str) -> (String, Vec<String>) {
    let lowered = lower(query, Context::default()).unwrap_or_else(|e| panic!("{query}: {e:?}"));
    assert_eq!(lowered.gave_up, None, "{query}");
    let left = lowered
        .left_out
        .iter()
        .map(|one| {
            query
                .get(one.at.start..one.at.end)
                .unwrap_or_default()
                .to_owned()
        })
        .collect();
    (lowered.module.write(), left)
}

fn module(query: &str) -> String {
    lowered(query).0
}

/// A filter that no aggregate reads is left out only of a call of a computed constant that stands
/// by itself: one that the query writes out counts the rows with it, and of anything else what it
/// would give is not said.
/// An aggregate of a constant counts the rows with the condition; of any other field the engine
/// is asked, and the condition is never dropped.
#[test]
fn a_condition_that_no_aggregate_reads_is_asked_of_the_engine() {
    let (made, left) = lowered("FROM i | STATS m = MAX(5) WHERE n > 1");
    assert!(
        made.contains(r#""where":"#) && !made.contains(r#""box""#),
        "{made}"
    );
    assert!(left.is_empty(), "{left:?}");
    for of in [
        "MAX(PI())",
        "(MAX(PI()))",
        "5",
        "MAX(PI()) + 1",
        "TO_UPPER(k)",
    ] {
        let (made, left) = lowered(&format!("FROM i | STATS m = {of} WHERE n > 1 BY k"));
        assert!(made.contains(r#""box":"WHERE""#), "{of}: {made}");
        assert!(left.is_empty(), "{of}: {left:?}");
    }
}

#[test]
fn an_average_of_a_constant_is_the_constant() {
    for of in ["AVG(5)", "MEDIAN(5)", "PERCENTILE(5, 90)"] {
        let made = module(&format!("FROM i | STATS m = {of}"));
        assert!(made.contains(r#""call":"cast""#), "{of}: {made}");
        assert!(!made.contains(r#""box""#), "{of}: {made}");
    }
}

/// Elasticsearch works most aggregates of a constant out before it reads a row, so that they
/// give the same over no rows. What the query computes is not worked out here.
#[test]
fn an_aggregate_of_a_computed_constant_is_asked_of_the_engine() {
    for (of, name) in [
        ("MIN(ABS(5))", "MIN"),
        ("MAX(PI())", "MAX"),
        ("SUM(1 + 1)", "SUM"),
        ("AVG(\"5\"::long)", "AVG"),
        ("TOP(ABS(5), 1, \"asc\")", "TOP"),
        ("WEIGHTED_AVG(a, TO_LONG(2))", "WEIGHTED_AVG"),
    ] {
        let made = module(&format!("FROM i | STATS m = {of}"));
        assert!(made.contains(&format!(r#""box":"{name}""#)), "{of}: {made}");
    }
    // The engine reads these of each row.
    for of in ["MAX(TO_LONG(\"5\"))", "COUNT(ABS(5))", "MAX(-null)"] {
        let made = module(&format!("FROM i | STATS m = {of}"));
        assert!(made.contains(r#""agg":"#), "{of}: {made}");
        for name in ["MAX", "COUNT"] {
            let boxed = format!(r#""box":"{name}""#);
            assert!(!made.contains(&boxed), "{of}: {made}");
        }
    }
}

/// A `window` has an aggregate, and one that the engine is asked for a constant makes none.
#[test]
fn an_inline_aggregate_of_a_constant_alone_is_a_column() {
    for by in ["", " BY k"] {
        let made = module(&format!(
            r#"FROM i | INLINE STATS p = TOP(0, 2, "asc"){by}"#
        ));
        assert!(
            made.contains(r#""box":"TOP""#) && !made.contains(r#""node":"window""#),
            "{by}: {made}"
        );
    }
}

/// A `WEIGHTED_AVG` is its quotient also inside a comparison, but not beside a function of
/// letter case, which a comparison reads past.
#[test]
fn a_compared_weighted_average_is_its_quotient() {
    let made = module("FROM i | STATS m = WEIGHTED_AVG(a, n) > 5 BY k");
    assert!(
        made.contains(r#""call":"divide""#) && !made.contains(r#""box":"WEIGHTED_AVG""#),
        "{made}"
    );
}

/// A constant beside null is no constant to aggregate, and a column is aggregated as it is.
#[test]
fn an_aggregate_of_a_column_and_of_null_are_not_those_of_a_constant() {
    let column = module("FROM i | STATS m = SUM(a)");
    assert!(column.contains(r#""agg":"sum","of":{"#), "{column}");
    let null = module("FROM i | STATS m = SUM(null)");
    assert!(!null.contains(r#""call":"multiply""#), "{null}");
}

#[test]
fn present_counts_above_zero_and_absent_at_zero() {
    for (of, op) in [("PRESENT", "gt"), ("ABSENT", "eq")] {
        let made = module(&format!("FROM i | STATS m = {of}(a)"));
        let says = format!(r#""test":{{"field":"$agg.1"}},"op":"{op}""#);
        assert!(made.contains(&says), "{of}: {made}");
    }
}

/// Elasticsearch may take a row that meets the condition for a value where there is no key, and
/// takes none for one where there is.
#[test]
fn present_and_absent_with_a_condition_and_no_key_are_asked_of_the_engine() {
    for of in ["PRESENT", "ABSENT"] {
        let alone = module(&format!("FROM i | STATS m = {of}(a) WHERE n > 1"));
        let keyed = module(&format!("FROM i | STATS m = {of}(a) WHERE n > 1 BY k"));
        let boxed = format!(r#""box":"{of}""#);
        assert!(alone.contains(&boxed), "{of}: {alone}");
        assert!(!keyed.contains(r#""box""#), "{of}: {keyed}");
    }
}

/// Elasticsearch reads `%{WORD:a b}` as plain text, and `(?<a:n:int>…)` as `n`, a number.
#[test]
fn a_grok_pattern_with_a_name_that_is_read_otherwise_is_asked_of_the_engine() {
    for odd in ["%{WORD:a b}", "(?<a:n:int>[0-9]+)", "(?'n'[0-9]+)"] {
        let made = module(&format!(r#"FROM i | GROK s """{odd}""" | KEEP a, n"#));
        assert!(made.contains(r#""box":"GROK""#), "{odd}: {made}");
    }
    let made = module(r#"FROM i | GROK s "%{WORD:a.b-c}" | KEEP `a.b-c`"#);
    assert!(!made.contains(r#""box""#), "{made}");
}

#[test]
fn the_first_and_the_least_are_told_apart() {
    let least = module("FROM i | STATS m = MIN(TO_INTEGER(a))");
    assert!(least.contains(r#""agg":"min""#), "{least}");
    let greatest = module("FROM i | STATS m = MAX(TO_INTEGER(a))");
    assert!(greatest.contains(r#""agg":"max""#), "{greatest}");
    let count = module("FROM i | STATS m = COUNT()");
    assert!(count.contains(r#""agg":"count""#), "{count}");
    let other = module("FROM i | STATS m = SUM()");
    assert!(other.contains(r#""box":"SUM""#), "{other}");
}

/// Addresses and versions have an order of their own, which no aggregate of a module has.
#[test]
fn the_least_of_versions_is_no_minimum_of_the_module() {
    for of in ["MIN(TO_VERSION(a))", "MAX(TO_IP(a))"] {
        let made = module(&format!("FROM i | STATS m = {of}"));
        assert!(!made.contains(r#""agg":"min""#), "{of}: {made}");
        assert!(!made.contains(r#""agg":"max""#), "{of}: {made}");
    }
}

/// Of two keys or two outputs of one name, the later one stands, and an output of a key's name
/// gives way to the key.
#[test]
fn the_earlier_of_two_names_that_stats_gives_is_left_out() {
    let (_, left) = lowered("FROM i | STATS COUNT(*) BY k = a, k = c");
    assert_eq!(left, ["k = a"]);
    let (_, left) = lowered("FROM i | STATS c = COUNT(*), c = MAX(a)");
    assert_eq!(left, ["c = COUNT(*)"]);
    let (_, left) = lowered("FROM i | STATS c = COUNT(*), d = SUM(a), c = MAX(a) BY k");
    assert_eq!(left, ["c = COUNT(*)"]);
    let (_, left) = lowered("FROM i | STATS COUNT(*) BY k = a, j = b, k = c");
    assert_eq!(left, ["k = a"]);
    let (_, left) = lowered("FROM i | STATS k = COUNT(*), d = SUM(a) BY k");
    assert_eq!(left, ["k = COUNT(*)"]);
}

/// A minus sign is part of the number that a part asks its operand for.
#[test]
fn a_number_below_zero_is_read_with_its_sign() {
    let never = r#"{"lit":false}"#;
    let made = module("FROM i | WHERE a == -5 AND a < -6");
    assert!(made.contains(never), "{made}");
    let made = module("FROM i | WHERE a == -7 AND a < -6");
    assert!(!made.contains(never), "{made}");
}

/// Beside a boolean, a text is one however it is written.
#[test]
fn a_boolean_is_one_however_its_text_is_written() {
    let made = module(r#"FROM i | EVAL b = a > 1 | WHERE b == "TRUE" AND b == "true""#);
    assert!(!made.contains(r#"{"lit":false}"#), "{made}");
}

/// A sum of integers is a `long`, and a sum of doubles is a double, which a division does not
/// cut.
#[test]
fn a_sum_keeps_the_type_of_what_it_adds_up() {
    let halved = |of: &str| module(&format!("FROM i | STATS s = SUM({of}) | EVAL d = s / 2"));
    let cut = r#""result":"truncate""#;
    assert!(halved("TO_INTEGER(a)").contains(cut));
    assert!(!halved("TO_DOUBLE(a)").contains(cut));
}

/// `TOP` of one value gives one value, and of two a list.
#[test]
fn the_top_of_one_is_one_value() {
    let single = |count: u32| {
        let made = module(&format!(
            "FROM i | STATS t = TOP(TO_INTEGER(a), {count}) | WHERE t == 1"
        ));
        made.contains(r#""elements":"single""#)
    };
    assert!(!single(1));
    assert!(single(2));
}

/// What a part absorbs is read as it is written, under `NOT NOT` too: no contradiction is looked
/// for in it.
#[test]
fn two_nots_in_what_is_absorbed_are_read_as_written() {
    let made = module(
        r#"FROM i | WHERE NOT (TO_LOWER(a) == "x" AND (TO_LOWER(a) == "x" OR NOT NOT (b == 1 AND b == 2)))"#,
    );
    assert!(!made.contains(r#"{"lit":false}"#), "{made}");
}
