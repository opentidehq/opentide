//! What values and rows cost by their size (specs/mir.md, "In full": "what it
//! makes counts as steps too").
//!
//! Like the budget itself, nothing is proved about these numbers: no answer
//! depends on them.
use vstd::prelude::*;

use opentide_semantics::words::{As, Case, ListKey, Maps, Quotient};

use crate::alike::Keys;
use crate::arithmetic::operand;
use crate::budget::{Budget, MOST_NESTED};
use crate::columns::column_of_row;
use crate::compared::{Comparison, Operator};
use crate::given::{Answer, Answers, Ended, Environment, Lacks, Row};
use crate::hunt::Met;
use crate::module::{Agg, Choice, Function};
use crate::past::{Known, Opened, Past};
use crate::price::price;
use crate::quick::{is_far, is_quick};
use crate::read::{characters, finite};
use crate::schedule::Trace;
use crate::table::Line;
use crate::value::Value;
use crate::work::read_json;

/// The bytes a value takes, its texts and what is inside it included. `None`
/// when it nests deeper than `room`.
///
/// A value stands in 32 bytes of its list or row. A list and a map also have a
/// block of their own, and each column of a row or a map takes 64 bytes and a
/// block for its name, 96 together for a short one.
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
            Some(bytes_of_all(all, room - 1)?.saturating_add(48))
        }
        Value::Map(all) => {
            if room == 0 {
                return None;
            }
            Some(bytes_of_row(all, room - 1)?.saturating_add(48))
        }
        _ => Some(32),
    }
}

/// The bytes of some values.
#[verus_spec(decreases room, 2nat)]
pub(crate) fn bytes_of_all(of: &Vec<Value>, room: usize) -> Option<u64> {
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
        let name = (of[i].0.as_str().len() as u64).saturating_add(64);
        sum = sum
            .saturating_add(name)
            .saturating_add(bytes(&of[i].1, room)?);
        i += 1;
    }
    Some(sum)
}

/// Holds this many bytes this many times.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
fn take(budget: &Budget, bytes: Option<u64>, times: usize) -> Result<(), Ended> {
    match bytes {
        Some(bytes) => budget.hold(bytes.saturating_mul(times as u64)),
        None => Err(Ended::Lacks(Lacks::Depth)),
    }
}

/// Of all that was made since this much was held, only this value stays.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn keep(budget: &Budget, before: u64, of: &Value) -> Result<(), Ended> {
    match bytes(of, MOST_NESTED) {
        Some(bytes) => budget.leave(before.saturating_add(bytes)),
        None => Err(Ended::Lacks(Lacks::Depth)),
    }
}

/// Of all that was made since this much was held, only these rows stay.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn keep_lines(budget: &Budget, before: u64, of: &Vec<Line>) -> Result<(), Ended> {
    budget.leave(before)?;
    hold_lines(budget, of)
}

/// Holds some values more.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn hold_values(budget: &Budget, of: &Vec<Value>) -> Result<(), Ended> {
    take(budget, bytes_of_all(of, MOST_NESTED), 1)
}

/// Holds each way to take one of every list, and takes the steps of finding
/// those that are the same.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn hold_ways(budget: &Budget, of: &Vec<Value>, list: ListKey) -> Result<(), Ended> {
    if !matches!(list, ListKey::Each | ListKey::Every) {
        return Ok(());
    }
    let mut ways: u64 = 1;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        ways = ways.saturating_mul(many(&of[i]).max(1));
        i += 1;
    }
    budget.spend(ways.saturating_mul(ways) / 16)?;
    budget.hold(ways.saturating_mul((of.len() as u64).saturating_mul(32).saturating_add(24)))?;
    hold_values(budget, of)
}

/// Takes the steps of finding the groups of a row's keys among this many, where
/// a key is compared with some of them, and new ones move numbers along.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn find_groups(
    budget: &Budget,
    keys: &Vec<Option<Vec<Value>>>,
    groups: usize,
) -> Result<(), Ended> {
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        if let Some(values) = &keys[i] {
            match bytes_of_all(values, MOST_NESTED) {
                Some(bytes) => sum = sum.saturating_add(bytes),
                None => return Err(Ended::Lacks(Lacks::Depth)),
            }
        }
        i += 1;
    }
    let moved = (groups as u64 / 512).saturating_mul(keys.len() as u64);
    budget.spend((sum / 64).saturating_add(moved))
}

/// Whether what the caller gives in a value can stand: it nests no deeper than
/// `room`, and no double in it is a NaN or an infinity, which no value is.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Range) || why == Ended::Lacks(Lacks::Depth),
    decreases room, 1nat,
)]
fn sound(of: &Value, room: usize) -> Result<(), Ended> {
    match of {
        Value::Real(bits) if !finite(*bits) => Err(Ended::Lacks(Lacks::Range)),
        Value::List(all) => {
            if room == 0 {
                return Err(Ended::Lacks(Lacks::Depth));
            }
            sound_all(all, room - 1)
        }
        Value::Map(all) => {
            if room == 0 {
                return Err(Ended::Lacks(Lacks::Depth));
            }
            sound_row(all, room - 1)
        }
        _ => Ok(()),
    }
}

/// The same of some values.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Range) || why == Ended::Lacks(Lacks::Depth),
    decreases room, 2nat,
)]
fn sound_all(of: &Vec<Value>, room: usize) -> Result<(), Ended> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        sound(&of[i], room)?;
        i += 1;
    }
    Ok(())
}

/// The same of a map or a row.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Range) || why == Ended::Lacks(Lacks::Depth),
    decreases room, 2nat,
)]
fn sound_row(of: &Vec<(String, Value)>, room: usize) -> Result<(), Ended> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        sound(&of[i].1, room)?;
        i += 1;
    }
    Ok(())
}

/// The same of some rows.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Range) || why == Ended::Lacks(Lacks::Depth),
)]
fn check_rows(of: &Vec<Row>) -> Result<(), Ended> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        sound_row(&of[i], MOST_NESTED)?;
        i += 1;
    }
    Ok(())
}

/// The same, of the events, the tables and the answers.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Range) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn check_given(t: &Trace, env: &Environment) -> Result<(), Ended> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= t.events@.len(),
        decreases t.events@.len() - i,
    ))]
    while i < t.events.len() {
        sound_row(&t.events[i].fields, MOST_NESTED)?;
        i += 1;
    }
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= env.references@.len(),
        decreases env.references@.len() - k,
    ))]
    while k < env.references.len() {
        check_rows(&env.references[k].1)?;
        k += 1;
    }
    check_boxes(&env.boxes)?;
    check_open(&env.open)
}

/// The same, of the boxes.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Range) || why == Ended::Lacks(Lacks::Depth),
)]
fn check_boxes(of: &Vec<(String, Answers)>) -> Result<(), Ended> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        check_answers(&of[i].1)?;
        i += 1;
    }
    Ok(())
}

/// The same, of the answers to open values.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Range) || why == Ended::Lacks(Lacks::Depth),
)]
fn check_open(of: &Vec<(String, Answer)>) -> Result<(), Ended> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        match &of[i].1 {
            Answer::Is(v) => sound(v, MOST_NESTED)?,
            Answer::Nth(_) => {}
        }
        i += 1;
    }
    Ok(())
}

/// The same, of a box's answers.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Range) || why == Ended::Lacks(Lacks::Depth),
)]
fn check_answers(of: &Answers) -> Result<(), Ended> {
    match &of.otherwise {
        Some(v) => sound(v, MOST_NESTED)?,
        None => {}
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.cases@.len(),
        decreases of.cases@.len() - i,
    ))]
    while i < of.cases.len() {
        let (args, v) = &of.cases[i];
        sound_all(args, MOST_NESTED)?;
        sound(v, MOST_NESTED)?;
        i += 1;
    }
    Ok(())
}

/// The bytes of a row and its block.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn row_bytes(of: &Row) -> Result<u64, Ended> {
    match bytes_of_row(of, MOST_NESTED) {
        Some(bytes) => Ok(bytes.saturating_add(40)),
        None => Err(Ended::Lacks(Lacks::Depth)),
    }
}

/// Holds a row this many times more.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn hold_line(budget: &Budget, of: &Line, times: usize) -> Result<(), Ended> {
    let row = match bytes_of_row(&of.row, MOST_NESTED) {
        Some(row) => Some(row.saturating_add(184)),
        None => None,
    };
    take(budget, row, times)
}

/// Holds what an aggregate reads of a row: each value, its place and a copy of
/// both, since they are put in order.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn hold_read(budget: &Budget, of: &Vec<Value>, places: usize) -> Result<(), Ended> {
    let each = (places as u64).saturating_mul(64).saturating_add(160);
    let rest = (of.len() as u64).saturating_mul(each);
    match bytes_of_all(of, MOST_NESTED) {
        Some(bytes) => budget.hold(bytes.saturating_mul(2).saturating_add(rest)),
        None => Err(Ended::Lacks(Lacks::Depth)),
    }
}

/// The same of one value, which stands in no list yet.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn hold_one(budget: &Budget, of: &Value, places: usize) -> Result<(), Ended> {
    let each = (places as u64).saturating_mul(64).saturating_add(160);
    match bytes(of, MOST_NESTED) {
        Some(bytes) => budget.hold(bytes.saturating_mul(2).saturating_add(each)),
        None => Err(Ended::Lacks(Lacks::Depth)),
    }
}

/// The bytes of a `scan`'s state.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn state_bytes(state: &Row) -> Result<u64, Ended> {
    match bytes_of_row(state, MOST_NESTED) {
        Some(bytes) => Ok(bytes.saturating_add(24)),
        None => Err(Ended::Lacks(Lacks::Depth)),
    }
}

/// How many rows a value becomes.
#[verus_spec]
fn listed(of: &Value, maps: Maps) -> usize {
    match of {
        Value::List(all) => all.len(),
        Value::Map(all) if matches!(maps, Maps::Entries) => all.len(),
        _ => 1,
    }
}

/// Holds a row for each element of the longest list in these columns.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn hold_expanded(
    budget: &Budget,
    of: &Line,
    columns: &Vec<(String, String)>,
    maps: Maps,
) -> Result<(), Ended> {
    let mut most: usize = 1;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        let long = listed(
            &column_of_row(&of.row, characters(columns[i].0.as_str()).as_slice()),
            maps,
        );
        if long > most {
            most = long;
        }
        i += 1;
    }
    hold_line(budget, of, most)
}

/// Holds a pair of rows for each match.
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

/// Holds the rows of each occurrence.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn hold_found(budget: &Budget, of: &Vec<Vec<Met<'_>>>) -> Result<(), Ended> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let mut k: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < of@.len(),
                k <= of@[i as int]@.len(),
            decreases of@[i as int]@.len() - k,
        ))]
        while k < of[i].len() {
            hold_line(budget, &of[i][k].of.line, 1)?;
            k += 1;
        }
        i += 1;
    }
    Ok(())
}

/// Holds some alerts' rows, which are raised, known and shown: three times.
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
        take(budget, bytes_of_lines(&of[i]), 3)?;
        i += 1;
    }
    Ok(())
}

/// Takes the steps of comparing a value with each of these. A pattern may start
/// at every character; the others read both sides once, and look each character
/// up in Unicode's tables where they fold it or cut words. What converts them
/// reads each as a number first. All are added before they are divided, so that
/// short texts are not free.
///
/// `contains` takes some 2 ns for a character and value, a step for 200. A plain
/// comparison of two values takes some 30 ns, a step for 16.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn hold_test(
    budget: &Budget,
    by: Comparison<'_>,
    tested: &Value,
    values: &Vec<Value>,
) -> Result<(), Ended> {
    let plain =
        matches!(by.op, Operator::Eq) && by.convert.is_none() && matches!(by.case, Case::Exact);
    let converts = by.convert.is_some() || matches!(by.op, Operator::Cidr);
    // A character looked up costs what some ten copied ones do.
    let looks_up =
        matches!(by.op, Operator::Word(..)) || matches!(by.case, Case::Simple | Case::Full);
    let elements = many(tested);
    let whole = long(tested);
    // A text that is searched is copied once for all of them, and a list of
    // texts for each.
    let once = matches!(tested, Value::Str(_))
        && matches!(by.convert, None | Some(As::Auto | As::Str))
        && matches!(
            by.op,
            Operator::Contains | Operator::Glob(_) | Operator::Prefix | Operator::Suffix
        );
    let copied = if looks_up { 16 } else { 128 };
    let mut compared: u64 = 0;
    let mut reads: u64 = if once { whole } else { 0 };
    let mut all_tried: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
            copied > 0,
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        let looked = long(&values[i]);
        let pairs = elements.saturating_mul(many(&values[i]));
        let read = if plain {
            // It ends where they differ.
            whole.min(looked)
        } else if once {
            looked
        } else {
            // Each is copied for each of the other.
            whole
                .saturating_mul(many(&values[i]))
                .saturating_add(looked.saturating_mul(elements))
        };
        let tried = match by.op {
            Operator::Glob(_) | Operator::Word(..) => whole.saturating_mul(looked),
            Operator::Contains => whole.saturating_mul(many(&values[i])).saturating_mul(10),
            _ => 0,
        };
        compared = compared.saturating_add(pairs);
        reads = reads.saturating_add(read);
        all_tried = all_tried.saturating_add(tried);
        i += 1;
    }
    let each = if converts {
        2
    } else if plain {
        16
    } else {
        4
    };
    budget.spend(
        (compared / each)
            .saturating_add(reads / copied)
            .saturating_add(all_tried / 2048),
    )
}

/// Holds some rows more.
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

/// Whether a function computes with numbers.
// unproved(no-promise): it only chooses between two prices
#[verus_spec]
fn is_arithmetic(of: &Function) -> bool {
    matches!(
        of,
        Function::Add
            | Function::Subtract
            | Function::Multiply
            | Function::Divide { .. }
            | Function::Modulo { .. }
            | Function::Round { .. }
            | Function::Bin { .. }
            | Function::ListSum
    )
}

/// Whether a double is among some values, or a list that may hold one.
#[verus_spec]
fn has_real(of: &Vec<Value>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if matches!(of[i], Value::Real(_) | Value::List(_)) {
            return true;
        }
        i += 1;
    }
    false
}

/// The steps of computing with two numbers: a double takes the most, which is made
/// with whole numbers of any size where 128 bits do not do.
#[verus_spec]
fn computed(of: &Function, a: &Value, b: &Value) -> u64 {
    let double = matches!(a, Value::Real(_)) || matches!(b, Value::Real(_));
    let lasts = matches!(a, Value::Duration(_)) && matches!(b, Value::Duration(_));
    match of {
        Function::Add | Function::Subtract | Function::Multiply => {
            if double && !is_quick(a, b) {
                100
            } else {
                1
            }
        }
        Function::Divide { result } => {
            let as_real = matches!(result, Choice::Set(Quotient::Real));
            if as_real && is_quick(a, b) {
                1
            } else if double || (as_real && lasts) {
                100
            } else {
                16
            }
        }
        _ => {
            if double {
                100
            } else {
                0
            }
        }
    }
}

/// How many elements a value has to a function that reads lists.
#[verus_spec]
pub(crate) fn many(of: &Value) -> u64 {
    match of {
        Value::List(all) => all.len() as u64,
        Value::Map(all) => all.len() as u64,
        _ => 1,
    }
}

/// The steps of finding which of these texts are the same: each is compared with
/// some of those before it, a step for each and one more for 64 characters.
#[verus_spec]
fn told_apart(of: &Vec<Value>) -> u64 {
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if let Value::Str(s) = &of[i] {
            sum = sum
                .saturating_add(s.as_str().len() as u64 / 64)
                .saturating_add(1);
        }
        i += 1;
    }
    sum
}

/// Takes the steps of an aggregate that adds up these values, where whole numbers
/// of any size take the most, or that tells them apart.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn add_up(budget: &Budget, by: &Agg, of: &Vec<Value>) -> Result<(), Ended> {
    if matches!(by, Agg::Distinct | Agg::Distincts) {
        return budget.spend(told_apart(of));
    }
    let each = match by {
        Agg::Variance(..) | Agg::Stdev(..) => 24,
        Agg::Sum | Agg::Avg => {
            if has_real(of) && is_far(of) {
                8
            } else {
                0
            }
        }
        _ => 0,
    };
    let root = match by {
        Agg::Stdev(..) if !has_real(of) => 400,
        Agg::Stdev(..) => {
            if is_far(of) {
                6000
            } else {
                1000
            }
        }
        _ => 0,
    };
    budget.spend((of.len() as u64).saturating_mul(each).saturating_add(root))
}

/// Takes the steps of putting a row in order by these values: a value is compared
/// about as often as the number of rows has digits.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn hold_place(budget: &Budget, of: &Vec<Value>) -> Result<(), Ended> {
    match bytes_of_all(of, MOST_NESTED) {
        Some(bytes) => budget.spend(bytes / 128),
        None => Err(Ended::Lacks(Lacks::Depth)),
    }
}

/// How many values stand in a value.
#[verus_spec]
pub(crate) fn parts(of: &Value) -> u64 {
    bytes(of, MOST_NESTED).unwrap_or(u64::MAX) / 32
}

/// How long a value is as a text, about.
#[verus_spec]
fn long(of: &Value) -> u64 {
    match of {
        Value::Str(s) => s.as_str().len() as u64,
        _ => bytes(of, MOST_NESTED).unwrap_or(u64::MAX),
    }
}

/// The bytes of some rows. The events behind them are counted where their set is
/// made, since rows share them.
#[verus_spec]
fn bytes_of_lines(of: &Vec<Line>) -> Option<u64> {
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        sum = sum
            .saturating_add(bytes_of_row(&of[i].row, MOST_NESTED)?)
            .saturating_add(184);
        i += 1;
    }
    Some(sum)
}

/// The bytes of some keys that may not be there.
#[verus_spec]
fn bytes_of_key(of: &Option<Vec<Value>>) -> Option<u64> {
    match of {
        Some(key) => bytes_of_all(key, MOST_NESTED),
        None => Some(0),
    }
}

/// The bytes of the keys that an alert is known by.
#[verus_spec]
fn bytes_of_keys(of: &Keys) -> Option<u64> {
    let mut sum = bytes_of_key(&of.dedup)?.saturating_add(bytes_of_key(&of.consumes)?);
    if let Some(all) = &of.suppression {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= all@.len(),
            decreases all@.len() - i,
        ))]
        while i < all.len() {
            sum = sum
                .saturating_add(bytes_of_key(&all[i])?)
                .saturating_add(32);
            i += 1;
        }
    }
    Some(sum)
}

/// The bytes of the alerts that later runs know, from this one on.
#[verus_spec]
fn bytes_of_known(of: &Vec<Known>, from: usize) -> Option<u64> {
    let mut sum: u64 = 0;
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        sum = sum
            .saturating_add(bytes_of_lines(&of[i].found.rows)?)
            .saturating_add(bytes_of_keys(&of[i].found.keys)?)
            .saturating_add(64);
        i += 1;
    }
    Some(sum)
}

/// The bytes of the alerts that are open.
#[verus_spec]
fn bytes_of_open(of: &Vec<Opened>) -> Option<u64> {
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        sum = sum
            .saturating_add(bytes_of_all(&of[i].key, MOST_NESTED)?)
            .saturating_add(48);
        i += 1;
    }
    Some(sum)
}

/// Of all that a run made, its alerts stay, what later runs know of them, those
/// that wait and those that are open. Of the alerts and of the known ones, those
/// from these on are new. An alert counts twice: it is copied for the consumer
/// at the end. Gives the bytes of all alerts, those before among them.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
pub(crate) fn keep_run(
    budget: &Budget,
    past: &Past,
    (from, from_known): (usize, usize),
    before: u64,
) -> Result<u64, Ended> {
    let mut raised = before;
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        decreases past.raised@.len() - i,
    ))]
    while i < past.raised.len() {
        let one = &past.raised[i];
        let (Some(rows), Some(shown)) = (
            bytes_of_lines(&one.rows),
            bytes_of_row(&one.payload, MOST_NESTED),
        ) else {
            return Err(Ended::Lacks(Lacks::Depth));
        };
        raised = raised
            .saturating_add(rows.saturating_mul(2))
            .saturating_add(shown.saturating_mul(2))
            .saturating_add(128);
        i += 1;
    }
    let (Some(known), Some(open)) = (
        bytes_of_known(&past.known, from_known),
        bytes_of_open(&past.open),
    ) else {
        return Err(Ended::Lacks(Lacks::Depth));
    };
    raised = raised.saturating_add(known);
    let mut waiting: u64 = 0;
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= past.waiting@.len(),
        decreases past.waiting@.len() - k,
    ))]
    while k < past.waiting.len() {
        let Some(rows) = bytes_of_lines(&past.waiting[k]) else {
            return Err(Ended::Lacks(Lacks::Depth));
        };
        waiting = waiting.saturating_add(rows);
        k += 1;
    }
    budget.leave(raised.saturating_add(waiting).saturating_add(open))?;
    Ok(raised)
}

/// Takes the steps of a call that its arguments don't pay for: what it makes can
/// be larger than they are together, or it reads one of them again for each part
/// of another.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
#[expect(clippy::too_many_lines, reason = "each function has an arm")]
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
    // What it reads again for each element.
    let steps = match of {
        Function::ListDistinct
        | Function::ListSort
        | Function::ListSum
        | Function::IndexOf
        | Function::Join => first.saturating_mul(whole) / 4096,
        // Each character is looked for among those.
        Function::Trim {
            chars: Some(chars), ..
        } => long(&args[0]).saturating_mul(chars.as_str().len() as u64) / 1024,
        // Each is looked up in Unicode's tables.
        Function::Lower { .. }
        | Function::Upper { .. }
        | Function::Trim { .. }
        | Function::Replace { .. } => long(&args[0]) / 32,
        // Every byte goes through its rounds, or is decoded.
        Function::Hash { .. } => long(&args[0]) / 128,
        Function::Base64Decode { .. }
        | Function::HexDecode { .. }
        | Function::UrlDecode { .. }
        | Function::ParseTime { .. } => long(&args[0]) / 256,
        _ => 0,
    };
    // What it makes: a text while it is made has four bytes for a character.
    let rest = whole.saturating_sub(long(&args[0]));
    let made = match of {
        Function::Join => first.saturating_mul(rest),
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
                first.saturating_mul(rest)
            } else {
                0
            }
        }
    };
    let with = if args.len() > 1 { long(&args[1]) } else { 0 };
    let read = long(&args[0]).saturating_mul(with) / 1024;
    let (read, texts) = match of {
        Function::IndexOf | Function::Split => (read, 0),
        Function::Replace { dialect: None, .. } => {
            let by = if args.len() > 2 { long(&args[2]) } else { 0 };
            (
                read,
                (long(&args[0]) / with.max(1))
                    .saturating_add(1)
                    .saturating_mul(by),
            )
        }
        Function::FormatNumber {
            width, decimals, ..
        } => (
            0,
            width
                .unwrap_or(0)
                .saturating_add(decimals.unwrap_or(0))
                .saturating_mul(first),
        ),
        // No letter writes more than nine characters.
        Function::FormatTime { format, .. } => (
            0,
            (format.as_str().len() as u64)
                .saturating_mul(9)
                .saturating_mul(first),
        ),
        _ => (0, 0),
    };
    if matches!(of, Function::ParseJson { .. }) {
        read_json(budget, &args[0])?;
    }
    let once = match (each_element, args.len()) {
        (false, 2) if is_arithmetic(of) => match (operand(&args[0]), operand(&args[1])) {
            (Some(a), Some(b)) => computed(of, &a, &b),
            // It is `missing`.
            _ => 1,
        },
        _ => match of {
            of if is_arithmetic(of) => {
                if has_real(args) {
                    100
                } else {
                    0
                }
            }
            // The format is read again each time, and so is the zone's file.
            Function::FormatTime { format, .. } | Function::ParseTime { format, .. } => {
                (format.as_str().len() as u64 / 8).saturating_add(2)
            }
            Function::DateDiff { .. } | Function::DatePart { .. } => 2,
            _ => price(of, args).unwrap_or(0),
        },
    };
    let times = if each_element { first } else { 1 };
    budget.spend(times.saturating_mul(once))?;
    budget.spend(steps.saturating_add(read))?;
    budget.hold(
        whole
            .saturating_add(made)
            .saturating_add(texts)
            .saturating_mul(4),
    )
}
