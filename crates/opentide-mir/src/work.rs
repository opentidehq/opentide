//! What comparing and searching costs (specs/mir.md, "In full": "a search that
//! can grow past reason takes a budget").
//!
//! A step stands for about half a microsecond, whatever takes it. Nothing is
//! proved about these numbers: no answer depends on them.

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

use opentide_semantics::words::{Clock, Edges};

use crate::alike::Keys as Alike;
use crate::budget::{Budget, MOST_NESTED};
use crate::entered::Entered;
use crate::given::{Ended, Lacks, Row};
use crate::module::{Alert, Dedup, Naming};
use crate::past::{Found, Known, Past};
use crate::read::characters;
use crate::size::{bytes_of_all, parts};
use crate::source::{Seen, begun, not_over};
use crate::stand::same_key;
use crate::table::Line;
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

/// Takes the steps of comparing the source of each event of a window with these
/// names, and of finding which events those are.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn search_sources(
    budget: &Budget,
    names: &Vec<String>,
    events: &Vec<Seen<'_>>,
    clock: Clock,
    (from, to, edges): (&Value, &Value, Edges),
) -> Result<(), Ended> {
    let (mut some, mut sum): (u64, u64) = (0, 0);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= events@.len(),
            some <= i,
        decreases events@.len() - i,
    ))]
    while i < events.len() {
        let at = match clock {
            Clock::Time => events[i].event().time,
            Clock::Arrived => events[i].event().arrived,
        };
        if begun(from, at, edges) && not_over(to, at, edges) {
            some += 1;
            sum = sum.saturating_add(events[i].event().source.as_str().len() as u64);
        }
        i += 1;
    }
    let each = (names.len() as u64).saturating_mul(some) / 8;
    let long = letters(names).saturating_mul(sum) / 256;
    let read = events.len() as u64 / 128;
    budget.spend(each.saturating_add(long).saturating_add(read))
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
pub(crate) fn widths(row: &Row) -> u64 {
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
    set: &Vec<String>,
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
    lay_columns(budget, wide, set.len() as u64, letters(set))
}

/// Takes the steps of setting this many columns of a row this wide, their names
/// this long together: each is compared with those behind it.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn lay_columns(budget: &Budget, wide: u64, set: u64, long: u64) -> Result<(), Ended> {
    let each = set.saturating_mul(16).saturating_add(long);
    budget.spend(wide.saturating_add(set).saturating_mul(each) / 1024)
}

/// How many dots a name has.
#[verus_spec]
fn dots(name: &str) -> u64 {
    let mut sum: u64 = 0;
    for c in name.chars() {
        if c == '.' {
            sum = sum.saturating_add(1);
        }
    }
    sum
}

/// Whether a name starts with another.
#[verus_spec]
fn goes_on(name: &[char], with: &str) -> bool {
    let mut rest = with.chars();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            rest.obeys_prophetic_iter_laws(),
            i <= name@.len(),
        decreases name@.len() - i,
    ))]
    while i < name.len() {
        match rest.next() {
            None => return true,
            Some(c) => {
                if name[i] != c {
                    return false;
                }
            }
        }
        i += 1;
    }
    rest.next().is_none()
}

/// Takes the steps of finding a column, and what a dotted name reads inside
/// one: every element of a list.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn find_column(budget: &Budget, row: &Row, name: &str) -> Result<(), Ended> {
    let long = name.len() as u64;
    let dots = dots(name);
    // Only a name with a dot in it is read into its characters.
    let name = if dots > 0 {
        characters(name)
    } else {
        Vec::new()
    };
    let mut inside: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= row@.len(),
        decreases row@.len() - i,
    ))]
    while dots > 0 && i < row.len() {
        if matches!(row[i].1, Value::List(_) | Value::Map(_))
            && goes_on(name.as_slice(), row[i].0.as_str())
        {
            inside = inside.saturating_add(parts(&row[i].1));
        }
        i += 1;
    }
    // The name is looked up whole, and cut at each dot. A comparison goes on for
    // as long as two names are the same.
    let each = (row.len() as u64).saturating_mul(long.saturating_add(16)) / 1024;
    let cuts = dots.saturating_add(1).saturating_mul(each);
    let copies = dots.saturating_mul(long) / 256;
    budget.spend(
        cuts.saturating_add(copies)
            .saturating_add(inside.saturating_mul(dots.min(4)) / 16),
    )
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
    // The names of each object that is open.
    let mut open: Vec<u64> = Vec::new();
    let mut pairs: u64 = 0;
    let mut quoted = false;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= text@.len(),
        decreases text@.len() - i,
    ))]
    while i < text.len() {
        let c = text[i];
        i += 1;
        if quoted {
            if c == '\\' && i < text.len() {
                i += 1;
            } else if c == '"' {
                quoted = false;
            }
        } else if c == '"' {
            quoted = true;
        } else if c == '{' {
            open.push(0);
        } else if c == ':' {
            if let Some(names) = open.pop() {
                pairs = pairs.saturating_add(names);
                open.push(names.saturating_add(1));
            }
        } else if c == '}' {
            let _ = open.pop();
        }
    }
    budget.spend((pairs / 32).saturating_add(text.len() as u64 / 64))
}

/// What comparing a key with another costs, 1024 of them a step. A comparison
/// goes on for as long as two are the same: that of a short key is never long,
/// but each value of it is one more to compare.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
fn weight(of: &Option<Vec<Value>>) -> Result<u64, Ended> {
    match of {
        None => Ok(16),
        Some(key) => match bytes_of_all(key, MOST_NESTED) {
            Some(bytes) => {
                let many = key.len() as u64;
                let free = many.saturating_mul(40).max(176);
                Ok(bytes
                    .saturating_sub(free)
                    .saturating_add(many.saturating_sub(1).saturating_mul(4))
                    .saturating_add(16))
            }
            None => Err(Ended::Lacks(Lacks::Depth)),
        },
    }
}

/// Takes the steps of comparing a key, where there is one, with so many.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn compare_with(
    budget: &Budget,
    of: &Option<Vec<Value>>,
    others: usize,
) -> Result<(), Ended> {
    budget.spend(weight(of)?.saturating_mul(others as u64) / 1024)
}

/// Takes the steps of comparing a value with so many.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn compare_value(budget: &Budget, of: &Value, others: usize) -> Result<(), Ended> {
    let each = parts(of).saturating_mul(32).saturating_add(64);
    budget.spend((each.saturating_mul(others as u64) / 1024).saturating_add(1))
}

/// Takes the steps of comparing each of these keys with so many.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn compare_each(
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
        sum = sum.saturating_add(weight(&of[i])?);
        i += 1;
    }
    budget.spend(sum.saturating_mul(others as u64) / 1024)
}

/// How many keys some rows have.
#[verus_spec]
fn keys_in(of: &Vec<Vec<Option<Vec<Value>>>>) -> usize {
    let mut sum: usize = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        sum = sum.saturating_add(of[i].len()).saturating_add(1);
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
    compare_each(budget, of, keys_in(others))
}

/// Takes the steps of comparing one place with so many, and of moving both.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn compare_key(budget: &Budget, of: &Vec<Value>, others: usize) -> Result<(), Ended> {
    match bytes_of_all(of, MOST_NESTED) {
        Some(bytes) => {
            let each = (bytes / 64).saturating_add(1);
            budget.spend(each.saturating_mul(others as u64) / 16)
        }
        None => Err(Ended::Lacks(Lacks::Depth)),
    }
}

/// Takes the steps of comparing the rows of a sequence with each other.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn search_rows(
    budget: &Budget,
    tables: &Vec<Vec<Entered>>,
    until: &Vec<Entered>,
) -> Result<(), Ended> {
    let mut sum = weigh_rows(until)?;
    let mut rows = until.len();
    let mut events = more_events(until);
    let (mut bare, mut read_bare) = weigh_bare(until);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tables@.len(),
        decreases tables@.len() - i,
    ))]
    while i < tables.len() {
        sum = sum.saturating_add(weigh_rows(&tables[i])?);
        events = events.saturating_add(more_events(&tables[i]));
        let (more, read) = weigh_bare(&tables[i]);
        bare = bare.saturating_add(more);
        read_bare = read_bare.saturating_add(read);
        rows = rows.saturating_add(tables[i].len());
        i += 1;
    }
    let rows = rows as u64;
    let read = events.saturating_mul(rows) / 32;
    budget.spend(
        (sum.saturating_mul(rows) / 1024)
            .saturating_add(read)
            .saturating_add(read_bare.saturating_mul(bare) / 1024),
    )
}

/// How many of these rows have no event behind them, and what comparing them
/// reads. Two of those are the same when all their columns are, and are gone
/// through until one differs: how far, the first of them and the two before each
/// tell.
#[verus_spec]
fn weigh_bare(of: &Vec<Entered>) -> (u64, u64) {
    let mut bare: Vec<usize> = Vec::new();
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < bare@.len() ==> (#[trigger] bare@[k]) < of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i].line.behind.is_empty() {
            let own = &of[i].line.row;
            let many = bare.len();
            let mut most: u64 = 0;
            if many > 0 {
                most = alike(own, &of[bare[0]].line.row);
            }
            if many > 1 {
                most = most.max(alike(own, &of[bare[many - 1]].line.row));
            }
            if many > 2 {
                most = most.max(alike(own, &of[bare[many - 2]].line.row));
            }
            sum = sum.saturating_add(most).saturating_add(16);
            bare.push(i);
        }
        i += 1;
    }
    (bare.len() as u64, sum)
}

/// What comparing two rows reads, 1024 of it a step: their columns up to the
/// first that differs, and that one.
#[verus_spec]
fn alike(a: &Row, b: &Row) -> u64 {
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a@.len(),
            i <= b@.len(),
        decreases a@.len() - i,
    ))]
    while i < a.len() && i < b.len() {
        let name = a[i].0.as_str().len() as u64;
        sum = sum
            .saturating_add(name)
            .saturating_add(16)
            .saturating_add(parts(&a[i].1).saturating_mul(32));
        if a[i].0 != b[i].0 || !same_key(&a[i].1, &b[i].1) {
            return sum;
        }
        i += 1;
    }
    sum
}

/// How many events stand behind those of these rows that have several.
#[verus_spec]
fn more_events(of: &Vec<Entered>) -> u64 {
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let many = of[i].line.behind.many();
        if many > 1 {
            sum = sum.saturating_add(many);
        }
        i += 1;
    }
    sum
}

/// What comparing each of these rows by its key costs.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
fn weigh_rows(of: &Vec<Entered>) -> Result<u64, Ended> {
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        sum = sum.saturating_add(weight(&of[i].key)?);
        i += 1;
    }
    Ok(sum)
}

/// Takes the steps of comparing the events behind each of these rows with those
/// behind the others.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn compare_events(budget: &Budget, of: &Vec<Line>) -> Result<(), Ended> {
    let others = (of.len() as u64).saturating_sub(1);
    budget.spend(all_events(of).saturating_mul(others) / 32)
}

/// What comparing an alert with another reads: its keys, or the events of its
/// rows, where `by_events` says so.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
fn alert_weight(of: &Found, by_events: bool) -> Result<u64, Ended> {
    let mut sum: u64 = if by_events { 16 } else { 0 };
    if let (true, Some(events)) = (by_events, &of.events) {
        let many = events.many();
        // Two events are told apart at once. Two trees are gone down until they
        // differ, which is further the more events they have, up to a point.
        let deep = if many > 24 {
            24
        } else if many > 1 {
            many
        } else {
            0
        };
        sum = sum
            .saturating_add(deep * 40)
            .saturating_add(many.saturating_mul(8));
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

/// How much comparing each of some alerts with one other reads.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
fn alert_weights(of: &Vec<Found>, by_events: bool) -> Result<u64, Ended> {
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
    Ok(sum)
}

/// Takes the steps of comparing the alerts of a run with each other and with
/// those that are open, where the rule asks.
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
    let others = (of.len() as u64).saturating_add(past.open.len() as u64);
    // Comparing two that have one event each takes some 5 ns, two by their keys
    // some 5 ns too, and one with those that stay open some 40 ns.
    let each = match rule.dedup {
        Some(Dedup::SameEvents(_)) => 2048,
        Some(Dedup::Joins(..)) => 192,
        _ => 1024,
    };
    budget.spend(alert_weights(of, by_events)?.saturating_mul(others) / each)
}

/// Takes the steps of comparing the alerts of a run with those that earlier
/// runs raised: only the time is read of one that lasts no longer.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn compare_raised(
    budget: &Budget,
    by_events: bool,
    of: &Vec<Found>,
    past: &Past,
    limit: Option<i64>,
    now: i64,
) -> Result<(), Ended> {
    let mut lasting: u64 = 0;
    let mut events: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= past.known@.len(),
            lasting <= i,
        decreases past.known@.len() - i,
    ))]
    while i < past.known.len() {
        let lasts = match limit {
            Some(limit) => i128::from(now) < i128::from(past.known[i].at) + i128::from(limit),
            None => true,
        };
        if lasts {
            lasting += 1;
            if by_events {
                events = events.saturating_add(alert_weight(&past.known[i].found, true)?);
            }
        }
        i += 1;
    }
    let many = of.len() as u64;
    let times = many.saturating_mul(past.known.len() as u64) / 256;
    let read = alert_weights(of, by_events)?
        .saturating_mul(lasting)
        .saturating_add(events.saturating_mul(many));
    budget.spend(times.saturating_add(read / if by_events { 2048 } else { 512 }))
}

/// Takes the steps of a consumer that reads every event behind these rows: rows
/// share their events, so there can be far more than the memory would hold.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn look_behind(budget: &Budget, of: &Vec<Line>) -> Result<(), Ended> {
    budget.spend(all_events(of) / 128)
}

/// How many events stand behind these rows, each counted for every row it is
/// behind.
#[verus_spec]
fn all_events(of: &Vec<Line>) -> u64 {
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        sum = sum.saturating_add(of[i].behind.many());
        i += 1;
    }
    sum
}

/// Takes the steps of looking for each of so many events behind the rows of each
/// of these alerts. One event is compared, among several it is looked up.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn look_among(budget: &Budget, of: &Vec<Known>, events: usize) -> Result<(), Ended> {
    let events = events as u64;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let rows = &of[i].found.rows;
        let some = if all_events(rows) > 1 { 24 } else { 128 };
        budget.spend(events / some + 1)?;
        i += 1;
    }
    Ok(())
}
