//! The keys of a row, by each option.
//!
//! Verus: out of scope (rule 1): tests

use opentide_mir::{Value, keys_of, same_key};
use opentide_semantics::words::{ListKey, MissingKey};

/// Keys written short: numbers, `-` for a missing one, `*` for a row alone.
fn keys(values: &[&[i64]], missing: MissingKey, list: ListKey) -> Vec<String> {
    let of: Vec<Value> = values
        .iter()
        .map(|v| match v {
            [] => Value::Missing,
            [n] => Value::Int(*n),
            all => Value::List(all.iter().map(|n| Value::Int(*n)).collect()),
        })
        .collect();
    keys_of(&of, missing, list)
        .iter()
        .map(|key| match key {
            None => "*".to_owned(),
            Some(values) => values
                .iter()
                .map(|v| match v {
                    Value::Int(n) => n.to_string(),
                    Value::Missing => "-".to_owned(),
                    Value::List(all) => format!("[{}]", all.len()),
                    _ => "?".to_owned(),
                })
                .collect::<Vec<_>>()
                .join(" "),
        })
        .collect()
}

#[test]
fn a_list_gives_each_different_element_or_itself_or_nothing() {
    let row: [&[i64]; 2] = [&[1, 2, 1], &[7, 8]];
    assert_eq!(
        keys(&row, MissingKey::Same, ListKey::Each),
        ["1 7", "1 8", "2 7", "2 8"]
    );
    assert_eq!(keys(&row, MissingKey::Same, ListKey::Whole), ["[3] [2]"]);
    assert_eq!(keys(&row, MissingKey::Same, ListKey::Missing), ["- -"]);
}

#[test]
fn every_counts_a_repeat_where_each_does_not() {
    assert_eq!(
        keys(&[&[1, 2, 1]], MissingKey::Same, ListKey::Every),
        ["1", "2", "1"]
    );
    let row: [&[i64]; 2] = [&[1, 1], &[7, 8]];
    assert_eq!(
        keys(&row, MissingKey::Same, ListKey::Every),
        ["1 7", "1 8", "1 7", "1 8"]
    );
    let empty = keys_of(&vec![Value::List(vec![])], MissingKey::Same, ListKey::Every);
    assert!(matches!(&empty[..], [Some(key)] if matches!(key[..], [Value::Missing])));
}

#[test]
fn a_missing_key_is_one_or_drops_the_row_or_leaves_it_alone() {
    let row: [&[i64]; 2] = [&[1], &[]];
    assert_eq!(keys(&row, MissingKey::Same, ListKey::Whole), ["1 -"]);
    assert!(keys(&row, MissingKey::Drop, ListKey::Whole).is_empty());
    assert_eq!(keys(&row, MissingKey::Alone, ListKey::Whole), ["*"]);
}

#[test]
fn no_key_terms_give_one_key_and_numbers_are_one_by_value() {
    assert_eq!(keys(&[], MissingKey::Drop, ListKey::Whole), [""]);
    let both = Value::List(vec![Value::Int(1), Value::Real(1.0_f64.to_bits())]);
    let found = keys_of(&vec![both], MissingKey::Same, ListKey::Each);
    assert_eq!(found.len(), 1);
    assert!(matches!(&found[0], Some(key) if same_key(&key[0], &Value::Int(1))));
}
