//! What comparing and searching costs (specs/mir.md, "In full": "a search that
//! can grow past reason takes a budget").
//!
//! A step stands for about half a microsecond, whatever takes it. Nothing is
//! proved about these numbers: no answer depends on them.

use vstd::prelude::*;

use crate::alike::Keys as Alike;
use crate::budget::{Budget, MOST_NESTED};
use crate::given::{Ended, Lacks, Row};
use crate::matching::starts_at;
use crate::module::{Alert, Dedup, Naming};
use crate::past::{Found, Past};
use crate::read::characters;
use crate::size::{bytes_of_all, many};
use crate::source::Event;
use crate::value::Value;

/// How long some names are together, and one more for each.
#[verus_spec]
fn letters(of: &Vec<String>) -> u64 {
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        sum = sum
            .saturating_add(of[i].as_str().len() as u64)
            .saturating_add(1);
        i += 1;
    }
    sum
}

/// Takes the steps of comparing the source of each event with these names.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn search_sources(
    budget: &Budget,
    names: &Vec<String>,
    events: &Vec<&Event>,
) -> Result<(), Ended> {
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= events@.len(),
        decreases events@.len() - i,
    ))]
    while i < events.len() {
        sum = sum.saturating_add(events[i].source.as_str().len() as u64);
        i += 1;
    }
    let each = (names.len() as u64).saturating_mul(events.len() as u64) / 8;
    let long = letters(names).saturating_mul(sum) / 256;
    budget.spend(each.saturating_add(long))
}

/// The steps of comparing one column's name with those of a `map`, 256 of
/// them one.
#[verus_spec]
fn naming(of: &Naming, name: u64) -> u64 {
    let like = letters(&of.like).saturating_mul(name.saturating_add(16));
    (of.names.len() as u64)
        .saturating_mul(4)
        .saturating_add(like)
}

/// How long the names of a row's columns are together.
#[verus_spec]
fn widths(row: &Row) -> u64 {
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= row@.len(),
        decreases row@.len() - i,
    ))]
    while i < row.len() {
        sum = sum.saturating_add(row[i].0.as_str().len() as u64);
        i += 1;
    }
    sum
}

/// Takes the steps of choosing a row's columns and setting so many.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn choose_columns(
    budget: &Budget,
    row: &Row,
    keep: &Option<Naming>,
    drop: &Naming,
    set: usize,
) -> Result<(), Ended> {
    let wide = row.len() as u64;
    let some = if wide == 0 { 1 } else { wide };
    let mean = (widths(row) / some).saturating_add(1);
    let named = match keep {
        Some(keep) => naming(keep, mean),
        None => 0,
    };
    let chosen = wide.saturating_mul(named.saturating_add(naming(drop, mean)));
    budget.spend(chosen / 256)?;
    lay_columns(budget, wide, set as u64)
}

/// Takes the steps of setting this many columns of a row this wide: each is
/// compared with those behind it.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn lay_columns(budget: &Budget, wide: u64, set: u64) -> Result<(), Ended> {
    budget.spend(wide.saturating_add(set).saturating_mul(set) / 32)
}

/// How many dots a name has.
#[verus_spec]
fn dots(name: &str) -> u64 {
    let mut sum: u64 = 0;
    let all = characters(name);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i] == '.' {
            sum = sum.saturating_add(1);
        }
        i += 1;
    }
    sum
}

/// Takes the steps of finding a column, and what a dotted name reads inside
/// one: every element of a list.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn find_column(budget: &Budget, row: &Row, name: &str) -> Result<(), Ended> {
    let wide = row.len() as u64;
    let dots = dots(name);
    if dots == 0 {
        return budget.spend(wide / 32);
    }
    let name = characters(name);
    let mut inside: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= row@.len(),
        decreases row@.len() - i,
    ))]
    while i < row.len() {
        let has = many(&row[i].1);
        if has > 16 && starts_at(name.as_slice(), 0, characters(row[i].0.as_str()).as_slice()) {
            inside = inside.saturating_add(has);
        }
        i += 1;
    }
    // The name is cut at each dot, and what is left of it copied.
    let cuts = dots.saturating_mul(wide.saturating_add(name.len() as u64 / 8));
    budget.spend((cuts / 32).saturating_add(inside / 4))
}

/// Takes the steps of reading a text as JSON, where a name is compared with
/// those that its object has.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn read_json(budget: &Budget, of: &Value) -> Result<(), Ended> {
    let Value::Str(text) = of else {
        return Ok(());
    };
    let text = characters(text.as_str());
    let mut names: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= text@.len(),
        decreases text@.len() - i,
    ))]
    while i < text.len() {
        if text[i] == ':' {
            names = names.saturating_add(1);
        }
        i += 1;
    }
    budget.spend((names.saturating_mul(names) / 64).saturating_add(text.len() as u64 / 64))
}

/// How many keys some rows have.
#[verus_spec]
fn keys_in(of: &Vec<Vec<Option<Vec<Value>>>>) -> u64 {
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        sum = sum.saturating_add(of[i].len() as u64);
        i += 1;
    }
    sum
}

/// Takes the steps of comparing a row's keys with those of other rows.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn compare_keys(
    budget: &Budget,
    of: &Vec<Option<Vec<Value>>>,
    others: &Vec<Vec<Option<Vec<Value>>>>,
) -> Result<(), Ended> {
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        sum = sum.saturating_add(weight(&of[i])?);
        i += 1;
    }
    let pairs = keys_in(others).saturating_add(others.len() as u64);
    budget.spend(sum.saturating_mul(pairs) / 16)
}

/// What comparing a key costs, 16 of them a step.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
fn weight(of: &Option<Vec<Value>>) -> Result<u64, Ended> {
    match of {
        None => Ok(1),
        Some(key) => match bytes_of_all(key, MOST_NESTED) {
            Some(bytes) => Ok((bytes / 256).saturating_add(1)),
            None => Err(Ended::Lacks(Lacks::Depth)),
        },
    }
}

/// Takes the steps of comparing one key with so many.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn compare_key(budget: &Budget, of: &Vec<Value>, others: usize) -> Result<(), Ended> {
    match bytes_of_all(of, MOST_NESTED) {
        Some(bytes) => {
            let each = (bytes / 256).saturating_add(1);
            budget.spend(each.saturating_mul(others as u64) / 16)
        }
        None => Err(Ended::Lacks(Lacks::Depth)),
    }
}

/// What comparing an alert with another costs, 16 of them a step: by its keys,
/// or by the events of its rows, where `by_events` says so.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
fn alert_weight(of: &Found, by_events: bool) -> Result<u64, Ended> {
    let mut sum: u64 = if by_events { 4 } else { 0 };
    let rows = &of.rows;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rows@.len(),
        decreases rows@.len() - i,
    ))]
    while by_events && i < rows.len() {
        sum = sum.saturating_add((rows[i].behind.len() as u64).saturating_mul(4));
        i += 1;
    }
    let Alike {
        dedup, suppression, ..
    } = &of.keys;
    if dedup.is_some() {
        sum = sum.saturating_add(weight(dedup)?);
    }
    if let Some(keys) = suppression {
        let mut k: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= keys@.len(),
            decreases keys@.len() - k,
        ))]
        while k < keys.len() {
            sum = sum.saturating_add(weight(&keys[k])?);
            k += 1;
        }
    }
    Ok(sum)
}

/// Takes the steps of comparing the alerts of a run with each other and with
/// those that earlier runs left, where the rule asks.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn compare_alerts(
    budget: &Budget,
    rule: &Alert,
    of: &Vec<Found>,
    past: &Past,
) -> Result<(), Ended> {
    let by_events = matches!(rule.dedup, Some(Dedup::SameEvents(_)));
    // Those that are open are copied too.
    let others = (of.len() as u64)
        .saturating_add(past.known.len() as u64)
        .saturating_add((past.open.len() as u64).saturating_mul(4));
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        sum = sum.saturating_add(alert_weight(&of[i], by_events)?);
        i += 1;
    }
    budget.spend(sum.saturating_mul(others) / 16)
}
