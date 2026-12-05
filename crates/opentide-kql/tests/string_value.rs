//! `inspect::string_value`: the value of a text the lexer reads as exactly one string token.

use opentide_kql::inspect::string_value;

#[test]
fn a_single_string_token_gives_its_value() {
    assert_eq!(string_value(r#""abc""#), Some("abc".to_owned()));
    assert_eq!(string_value("'it'"), Some("it".to_owned()));
    assert_eq!(string_value(r#""""#), Some(String::new()));
    // Prefixes, verbatim quotes and escapes are read as the analysis reads them.
    assert_eq!(string_value(r#"h"x""#), Some("x".to_owned()));
    assert_eq!(string_value(r#"@"a""b""#), Some(r#"a"b"#.to_owned()));
    assert_eq!(string_value(r#""a\tb""#), Some("a\tb".to_owned()));
}

#[test]
fn any_other_text_gives_none() {
    // One token that is not a string, none, and more than one.
    assert_eq!(string_value("abc"), None);
    assert_eq!(string_value("42"), None);
    assert_eq!(string_value(""), None);
    assert_eq!(string_value(r#""a" "b""#), None);
    assert_eq!(string_value(r#""a"x"#), None);
    assert_eq!(string_value(r#" "a""#), None);
}
