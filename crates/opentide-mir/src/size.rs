//! What values and rows cost by their size (specs/mir.md, "In full": "what it
//! makes counts as steps too").
//!
//! Like the budget itself, nothing is proved about these numbers: no answer
//! depends on them.

use vstd::prelude::*;

use crate::budget::{Budget, MOST_NESTED};
use crate::columns::column_of_row;
use crate::given::{Ended, Lacks};
use crate::module::Function;
use crate::read::characters;
use crate::table::Line;
use crate::value::Value;

/// How many bytes a step makes.
#[verus_verify]
const STEP: u64 = 64;

/// The bytes that making a value takes, its texts and what is inside it
/// included. A text's characters are four bytes each while it is made. `None`
/// when it nests deeper than `room`.
#[verus_spec(decreases room, 1nat)]
fn bytes(of: &Value, room: usize) -> Option<u64> {
    match of {
        Value::Str(s) => Some(
            (s.as_str().len() as u64)
                .saturating_mul(4)
                .saturating_add(48),
        ),
        Value::List(all) => {
            if room == 0 {
                return None;
            }
            Some(bytes_of_all(all, room - 1)?.saturating_add(32))
        }
        Value::Map(all) => {
            if room == 0 {
                return None;
            }
            Some(bytes_of_row(all, room - 1)?.saturating_add(32))
        }
        _ => Some(32),
    }
}

/// The bytes of some values.
#[verus_spec(decreases room, 2nat)]
fn bytes_of_all(of: &Vec<Value>, room: usize) -> Option<u64> {
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        sum = sum.saturating_add(bytes(&of[i], room)?);
        i += 1;
    }
    Some(sum)
}

/// The bytes of a map or a row.
#[verus_spec(decreases room, 2nat)]
fn bytes_of_row(of: &Vec<(String, Value)>, room: usize) -> Option<u64> {
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let name = (of[i].0.as_str().len() as u64).saturating_add(48);
        sum = sum
            .saturating_add(name)
            .saturating_add(bytes(&of[i].1, room)?);
        i += 1;
    }
    Some(sum)
}

/// The bytes of the events a row stands for.
#[verus_spec]
fn bytes_of_ids(of: &Vec<String>) -> u64 {
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        sum = sum.saturating_add((of[i].as_str().len() as u64).saturating_add(48));
        i += 1;
    }
    sum
}

/// Takes the steps of making this many bytes this many times.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
fn spend(budget: &Budget, bytes: Option<u64>, times: usize) -> Result<(), Ended> {
    match bytes {
        Some(bytes) => budget.spend(bytes.saturating_mul(times as u64) / STEP),
        None => Err(Ended::Lacks(Lacks::Depth)),
    }
}

/// Takes the steps of a value.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn hold(budget: &Budget, of: &Value) -> Result<(), Ended> {
    spend(budget, bytes(of, MOST_NESTED), 1)
}

/// Takes the steps of making a row this many times.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn hold_line(budget: &Budget, of: &Line, times: usize) -> Result<(), Ended> {
    let row = match bytes_of_row(&of.row, MOST_NESTED) {
        Some(row) => Some(
            row.saturating_add(bytes_of_ids(&of.behind))
                .saturating_add(160),
        ),
        None => None,
    };
    spend(budget, row, times)
}

/// How many rows a value becomes, at most.
#[verus_spec]
fn listed(of: &Value) -> usize {
    match of {
        Value::List(all) => all.len(),
        Value::Map(all) => all.len(),
        _ => 1,
    }
}

/// Takes the steps of a row for each element of the longest list in these
/// columns.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn hold_expanded(
    budget: &Budget,
    of: &Line,
    columns: &Vec<(String, String)>,
) -> Result<(), Ended> {
    let mut most: usize = 1;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        let long = listed(&column_of_row(
            &of.row,
            characters(columns[i].0.as_str()).as_slice(),
        ));
        if long > most {
            most = long;
        }
        i += 1;
    }
    hold_line(budget, of, most)
}

/// Takes the steps of a pair of rows for each match.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn hold_pairs(
    budget: &Budget,
    left: &Vec<Line>,
    right: &Vec<Line>,
    found: &Vec<Vec<usize>>,
) -> Result<(), Ended> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= found@.len(),
        decreases found@.len() - i,
    ))]
    while i < found.len() && i < left.len() {
        hold_line(budget, &left[i], found[i].len())?;
        let mut k: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < found@.len(),
                k <= found@[i as int]@.len(),
            decreases found@[i as int]@.len() - k,
        ))]
        while k < found[i].len() {
            let j = found[i][k];
            if j < right.len() {
                hold_line(budget, &right[j], 1)?;
            }
            k += 1;
        }
        i += 1;
    }
    Ok(())
}

/// Takes the steps of some alerts' rows.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn hold_tables(budget: &Budget, of: &Vec<Vec<Line>>) -> Result<(), Ended> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        hold_lines(budget, &of[i])?;
        i += 1;
    }
    Ok(())
}

/// Takes the steps of comparing a row's keys with those of this many others.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn hold_keys(
    budget: &Budget,
    of: &Vec<Option<Vec<Value>>>,
    others: usize,
) -> Result<(), Ended> {
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if let Some(key) = &of[i] {
            match bytes_of_all(key, MOST_NESTED) {
                Some(more) => sum = sum.saturating_add(more),
                None => return Err(Ended::Lacks(Lacks::Depth)),
            }
        }
        i += 1;
    }
    budget.spend(sum.saturating_mul(others as u64) / 1024)
}

/// Takes the steps of comparing a value with each of these.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn hold_test(budget: &Budget, tested: &Value, values: &Vec<Value>) -> Result<(), Ended> {
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        sum = sum
            .saturating_add(many(&values[i]))
            .saturating_add(long(tested).saturating_mul(long(&values[i])) / 1024);
        i += 1;
    }
    budget.spend(sum.saturating_mul(many(tested)) / 4)
}

/// Takes the steps of some rows.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn hold_lines(budget: &Budget, of: &Vec<Line>) -> Result<(), Ended> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        hold_line(budget, &of[i], 1)?;
        i += 1;
    }
    Ok(())
}

/// How many elements a value has to a function that reads lists.
#[verus_spec]
fn many(of: &Value) -> u64 {
    match of {
        Value::List(all) => all.len() as u64,
        Value::Map(all) => all.len() as u64,
        _ => 1,
    }
}

/// How long a value is as a text, about.
#[verus_spec]
fn long(of: &Value) -> u64 {
    match of {
        Value::Str(s) => s.as_str().len() as u64,
        _ => 32,
    }
}

/// Takes the steps of a call that its arguments don't pay for: what it makes can
/// be larger than they are together, or it reads one of them again for each part
/// of another.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn hold_call(
    budget: &Budget,
    of: &Function,
    args: &Vec<Value>,
    each_element: bool,
) -> Result<(), Ended> {
    if args.is_empty() {
        return Ok(());
    }
    let first = many(&args[0]);
    // One argument with itself, and each with every element of the first.
    let Some(whole) = bytes_of_all(args, MOST_NESTED) else {
        return Err(Ended::Lacks(Lacks::Depth));
    };
    let again = match of {
        Function::ListDistinct
        | Function::ListSort
        | Function::ListSum
        | Function::IndexOf
        | Function::Join => first.saturating_mul(whole) / 64,
        Function::ListZip => {
            let mut most: u64 = 0;
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= args@.len(),
                decreases args@.len() - i,
            ))]
            while i < args.len() {
                let n = many(&args[i]);
                if n > most {
                    most = n;
                }
                i += 1;
            }
            most.saturating_mul(args.len() as u64).saturating_mul(32)
        }
        _ => {
            if each_element {
                first.saturating_mul(whole)
            } else {
                0
            }
        }
    };
    let with = if args.len() > 1 { long(&args[1]) } else { 0 };
    let read = long(&args[0]).saturating_mul(with) / 16;
    let texts = match of {
        Function::IndexOf | Function::Split => read,
        Function::Replace { .. } => {
            let places = long(&args[0]) / with.max(1);
            let by = if args.len() > 2 { long(&args[2]) } else { 0 };
            read.saturating_add(places.saturating_add(1).saturating_mul(by))
        }
        Function::FormatNumber {
            width, decimals, ..
        } => width
            .unwrap_or(0)
            .saturating_add(decimals.unwrap_or(0))
            .saturating_mul(first)
            .saturating_mul(16),
        _ => 0,
    };
    spend(budget, Some(again.saturating_add(texts)), 1)
}
