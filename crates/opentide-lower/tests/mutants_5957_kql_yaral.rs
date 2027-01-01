//! Kusto's `parse` and the names of YARA-L's nested elements (#5957).

use opentide_kql::Dialect;
use opentide_lower::{kql, yaral};

/// The test that `parse` works out once, without where its parts are.
fn fits(query: &str) -> String {
    let written = kql::lower(query, Dialect::Sentinel)
        .unwrap_or_else(|e| panic!("{query}: {e}"))
        .module
        .write();
    let after = written
        .split_once(r#"["parse::fits","#)
        .map_or("", |(_, after)| after);
    after
        .split_once(r#""set":[["n","#)
        .map_or("", |(before, _)| before)
        .to_owned()
}

/// A value that is not of its type empties every column, unless `parse` is relaxed.
#[test]
fn a_typed_column_is_part_of_the_match_unless_parse_is_relaxed() {
    // A number is scanned where it stands: the match itself asks for its digits.
    let strict = fits(r#"T | parse x with "n=" n:long"#);
    assert!(strict.contains(r#"[0-9]+)"#), "{strict}");
    let time = fits(r#"T | parse x with "n=" n:datetime"#);
    assert!(time.starts_with(r#"{"bool":{"all":["#), "{time}");
    assert!(time.contains(r#"{"present":"#), "{time}");
    for query in [
        r#"T | parse x with "n=" n:string"#,
        r#"T | parse kind=relaxed x with "n=" n:long"#,
        r#"T | parse kind=relaxed x with "n=" n:datetime"#,
    ] {
        let of = fits(query);
        assert!(of.starts_with(r#"{"bool":{"test":"#), "{of}");
        assert!(!of.contains(r#"{"present":"#), "{of}");
        assert!(!of.contains(r#"[0-9]+)"#), "{of}");
    }
}

/// A list in a list: each level has a name of its own.
#[test]
fn the_elements_of_a_list_in_a_list_have_names_of_their_own() {
    let lowered = yaral::lower(r#"ip = "1""#).unwrap_or_else(|e| panic!("{e:?}"));
    let written = lowered.module.write();
    assert!(written.contains(r#""as":"$m2""#), "{written}");
}
