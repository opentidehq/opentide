//! R5 on small lists: what is `SET`, removed and added.

use super::{missing, set_fields};

#[test]
fn set_fields_are_the_present_ones_that_differ() {
    assert_eq!(
        set_fields(&[true, false, true, true], &[false, false, true, false]),
        [0, 3]
    );
    assert!(set_fields(&[false], &[false]).is_empty());
}

#[test]
fn missing_repeats_nothing() {
    let list = |items: &[&str]| items.iter().map(|s| (*s).to_owned()).collect::<Vec<_>>();
    assert_eq!(
        missing(&list(&["b", "a", "b", "c"]), &list(&["c"])),
        list(&["b", "a"])
    );
    assert!(missing(&list(&["a", "a"]), &list(&["a"])).is_empty());
}
