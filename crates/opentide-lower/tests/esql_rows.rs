//! ES|QL: which way `:` matches a value, what a literal in a list is, and how an IPv4 address is
//! ordered.

use opentide_lower::esql::{Context, lower};

/// The module of a query that is lowered without giving up.
fn module(query: &str) -> String {
    let lowered = lower(query, Context::default()).unwrap_or_else(|e| panic!("{query}: {e:?}"));
    assert_eq!(lowered.gave_up, None, "{query}");
    lowered.module.write()
}

/// The module of a `WHERE` over indices that follow ECS.
fn matched(condition: &str) -> String {
    module(&format!("FROM logs-* | WHERE {condition}"))
}

/// Whether the match is left as a box.
fn boxed(module: &str) -> bool {
    module.contains("\"box\":\"MATCH\"")
}

/// A field that ECS maps as text is matched by its words. Where the columns are no longer those of
/// the index, or the field stands in parentheses before a cast, ECS does not say what it is, and
/// the match is of the text that the query has.
#[test]
fn a_field_of_ecs_text_is_matched_by_its_words_only_where_it_is_read_as_it_is() {
    let words = |module: &str| module.contains("\"op\":\"word\"");
    let direct = matched(r#"message : "a b""#);
    assert!(words(&direct), "{direct}");
    assert!(!direct.contains("esql:mapping:"), "{direct}");
    for condition in [
        r#"(message)::keyword : "a b""#,
        r#"message::keyword::keyword : "a b""#,
    ] {
        let made = matched(condition);
        assert!(!words(&made), "{condition}: {made}");
    }
    let kept = module(r#"FROM logs-* | KEEP message | WHERE message : "a b""#);
    assert!(!words(&kept), "{kept}");
}

/// A text column is compared with the text.
#[test]
fn a_text_column_is_equal_to_the_text_it_is_matched_with() {
    let made = module(r#"ROW x = "a b" | WHERE x : "a b""#);
    assert!(!boxed(&made), "{made}");
    assert!(made.contains("\"op\":\"eq\""), "{made}");
}

/// An address field is matched with a network by CIDR, with an address by equality, and with any
/// other text not at all.
#[test]
fn an_address_field_takes_a_network_or_an_address() {
    let network = matched(r#"source.ip : "10.0.0.0/8""#);
    assert!(network.contains("\"op\":\"cidr\""), "{network}");
    let address = matched(r#"source.ip : "10.0.0.1""#);
    assert!(!boxed(&address), "{address}");
    assert!(address.contains("\"op\":\"eq\""), "{address}");
    assert!(!address.contains("\"op\":\"cidr\""), "{address}");
    let other = matched(r#"source.ip : "abc""#);
    assert!(boxed(&other), "{other}");
}

/// A time field is equal only to a time that is written with a part of a second.
#[test]
fn a_time_field_takes_a_time_with_a_part_of_a_second() {
    assert!(!boxed(&matched(r#"@timestamp : "2024-01-01T00:00:00.5Z""#)));
    for text in ["2024-01-01T00:00:00Z", "abc.5"] {
        let made = matched(&format!("@timestamp : \"{text}\""));
        assert!(boxed(&made), "{text}: {made}");
    }
}

/// A field that nothing is known of is not matched with what looks like a network or a time.
#[test]
fn an_unknown_field_is_not_matched_with_a_network_or_a_time() {
    for text in ["10.0.0.0/8", "2024-01-01"] {
        let made = module(&format!("FROM t | WHERE x : \"{text}\""));
        assert!(boxed(&made), "{text}: {made}");
        // Nor is it open between the text and its words.
        assert!(!made.contains("esql:mapping:x"), "{text}: {made}");
    }
    let made = module(r#"FROM t | WHERE x : "a""#);
    assert!(!boxed(&made), "{made}");
}

/// Against an IPv4 address, only the field is asked whether it is below IPv6; against another
/// address, both are.
#[test]
fn an_order_of_addresses_asks_the_constant_only_where_it_is_not_ipv4() {
    let asked = |address: &str| {
        matched(&format!("source.ip < \"{address}\""))
            .matches("\"::/80\"")
            .count()
    };
    assert_eq!(asked("10.0.0.1"), 1);
    assert_eq!(asked("2001:db8::1"), 2);
}

/// A number in a list keeps its sign.
#[test]
fn a_list_keeps_the_sign_of_its_numbers() {
    let made = module("ROW a = [-1, -2]");
    assert!(made.contains("\"const\":[-1,-2]"), "{made}");
}

/// A text is matched by its words only where it has words of letters, digits and `_`: one with
/// another character is not one word, and one of spaces alone is not no words.
#[test]
fn a_text_that_is_not_plain_words_is_not_matched_by_words() {
    for (text, values) in [("a-b", "[{\"const\":\"a-b\"}]"), ("  ", "[]")] {
        let made = matched(&format!("message : \"{text}\""));
        let words = format!("\"op\":\"word\",\"values\":{values}");
        assert!(!made.contains(&words), "{text}: {made}");
    }
}

/// `CASE` has one value only where each value it can give is one: a field that may hold several, as
/// a value or as the last, is compared element by element.
#[test]
fn a_case_may_have_several_values_where_one_of_its_values_may() {
    let several = |case: &str| {
        let made = module(&format!("FROM t | EVAL c = {case} | WHERE c == \"a\""));
        let test = made.split("\"where\":").nth(1).unwrap_or_default();
        test.contains("\"elements\":\"single\"")
    };
    assert!(several("CASE(k > 1, y, \"a\")"));
    assert!(several("CASE(k > 1, \"a\", y)"));
    assert!(!several("CASE(k > 1, \"b\", \"a\")"));
}

/// A star in backquotes is a character, which a module's pattern of names cannot say: of the
/// columns of an index, which nobody listed, `KEEP` and `DROP` with one are asked of the engine.
/// Elasticsearch 9.5.6 keeps `id` and `a*` of the first, and drops only `a*` in the second. So is
/// a `$` right behind a star.
#[test]
fn a_pattern_with_a_star_in_backquotes_is_asked_of_the_engine() {
    for (command, called) in [
        ("KEEP id, `a*`*", "KEEP"),
        ("DROP `a*`*", "DROP"),
        ("KEEP id, *`$x`", "KEEP"),
        ("DROP *`$x`", "DROP"),
    ] {
        let made = module(&format!("FROM t | EVAL `a*` = 1 | {command}"));
        let asked = format!("\"box\":\"{called}\"");
        assert!(made.contains(&asked), "{command}: {made}");
        assert!(!made.contains("_like"), "{command}: {made}");
        let known = module(&format!("ROW ab = 1, `a*` = 1, id = 2 | {command}"));
        assert!(!known.contains(&asked), "{command}: {known}");
    }
    // What the command takes away is not written again after the question.
    for (query, gone) in [
        ("FROM t | DROP @timestamp, `a*`*", "@timestamp"),
        ("FROM t | KEEP id, `a*`*", "@timestamp"),
        ("FROM t METADATA _id | KEEP id, `a*`*", "_id"),
    ] {
        let made = module(query);
        assert!(!made.contains(&format!("[\"{gone}\"")), "{query}: {made}");
    }
    let stays = module("FROM t | KEEP @timestamp, `a*`*");
    assert!(stays.contains("[\"@timestamp\""), "{stays}");
    let plain = module("FROM t | DROP a*b*");
    assert!(plain.contains(r#""drop_like":["a*b*"]"#), "{plain}");
}
