//! What a row means once filled is proved for tidy rows
//! (`opentide_lower::told::filled`): the rows of ES|QL are all tidy.

use opentide_lower::esql;
use opentide_lower::fill::Template;
use opentide_lower::profile::Lowers;
use opentide_lower::told::filled::{is_tidy, is_tidy_test};

#[test]
fn every_row_of_esql_with_an_expression_is_tidy() {
    let mut rows = 0;
    let mut untidy = Vec::new();
    for (of, name, row) in esql::profile().rows() {
        let tidy = match &row.lowers {
            Lowers::Term(template) => is_tidy(template),
            Lowers::Test(template) => is_tidy_test(template),
            _ => continue,
        };
        rows += 1;
        if !tidy {
            untidy.push(format!("{of} {name}"));
        }
    }
    assert!(rows > 0);
    assert_eq!(untidy, Vec::<String>::new());
}

#[test]
fn a_row_that_reads_more_than_its_arguments_is_not_tidy() {
    for text in [
        r#"{"field": "message"}"#,
        r#"{"run": "end"}"#,
        r#"{"element": "it"}"#,
        r#"{"call": "bin", "args": [{"arg": 0}], "width": {"bare": 1}}"#,
        r#"{"call": "url_decode", "args": [{"arg": 0}], "on_fail": "keep"}"#,
        r#"{"open": "any", "id": "a:b", "reason": "c"}"#,
        r#"{"call": "list_map", "args": [{"arg": 0}], "as": "it", "do": {"element": "it"}}"#,
    ] {
        let template = Template::read(text).expect("the text is JSON");
        assert!(!is_tidy(&template), "{text}");
    }
    let test = Template::read(r#"{"test": {"row": "values"}, "op": "eq", "values": [{"arg": 0}]}"#)
        .expect("the text is JSON");
    assert!(!is_tidy_test(&test));
}
