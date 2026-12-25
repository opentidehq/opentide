//! The operators on texts, on values that are none.
//!
//! Verus: out of scope (rule 1): tests

use opentide_mir::{Comparison, Operator, Value, compare};
use opentide_semantics::truth::Truth;
use opentide_semantics::words::{As, Case, Wildcards};

fn holds(op: Operator, convert: Option<As>, a: &Value, b: &str) -> Truth {
    let by = Comparison {
        op,
        case: Case::Exact,
        convert,
    };
    let Ok(says) = compare(by, a, &Value::Str(b.to_owned())) else {
        panic!("no comparison takes that many steps");
    };
    says
}

const TEXTS: [Operator; 4] = [
    Operator::Prefix,
    Operator::Suffix,
    Operator::Contains,
    Operator::Glob(Wildcards::StarMark),
];

#[test]
fn a_number_matches_no_text_until_it_is_converted() {
    for op in TEXTS {
        let five = Value::Int(5);
        assert!(matches!(holds(op, None, &five, "5"), Truth::False));
        for to in [As::Str, As::Auto] {
            assert!(matches!(holds(op, Some(to), &five, "5"), Truth::True));
        }
        assert!(matches!(
            holds(op, None, &Value::Missing, "5"),
            Truth::Unknown
        ));
    }
}

#[test]
fn auto_compares_numbers_by_value_and_searches_them_as_text() {
    let text = Value::Str("007".to_owned());
    let auto = |op, b| holds(op, Some(As::Auto), &text, b);
    assert!(matches!(auto(Operator::Eq, "7"), Truth::True));
    assert!(matches!(auto(Operator::Contains, "00"), Truth::True));
    assert!(matches!(auto(Operator::Prefix, "7"), Truth::False));
}
