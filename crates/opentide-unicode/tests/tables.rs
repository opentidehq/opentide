//! What the proofs take as given of the tables, that they are in order, is
//! counted here.
//!
//! Verus: out of scope (rule 1): tests

use opentide_semantics::unicode::{Mapping, Property, WordBreak};
use opentide_unicode::{breaks, several, singles, spans};

#[test]
fn spans_are_in_order_and_apart() {
    use Property::{CaseIgnorable, Cased, Digit, Letter, Pictographic, Space};
    for of in [Letter, Digit, Space, Cased, CaseIgnorable, Pictographic] {
        let table = spans(of);
        assert!(!table.is_empty());
        assert!(table.iter().all(|w| w.0 <= w.1));
        assert!(table.windows(2).all(|w| w[0].1 < w[1].0));
    }
    let table = breaks();
    assert!(table.iter().all(|w| w.0 <= w.1));
    assert!(table.windows(2).all(|w| w[0].1 < w[1].0));
    assert!(table.iter().all(|w| !matches!(w.2, WordBreak::Other)));
}

#[test]
fn mappings_are_in_order() {
    for of in [Mapping::Fold, Mapping::Lower, Mapping::Upper] {
        assert!(singles(of).windows(2).all(|w| w[0].0 < w[1].0));
        assert!(several(of).windows(2).all(|w| w[0].0 < w[1].0));
        assert!(!singles(of).is_empty() && !several(of).is_empty());
    }
}
