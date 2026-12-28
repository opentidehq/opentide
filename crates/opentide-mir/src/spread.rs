//! The rows that one row gives: one for each element of its lists (specs/mir.md, "Plans").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, Tuple};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{expanded, longest};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::down;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Record, Text, Value as Means, column, listed, one as means_one, over, with,
};
use opentide_semantics::words::{DropKeep, Maps};

use crate::budget::Budget;
use crate::columns::column_of_row;
use crate::constant::set;
use crate::given::{Ended, Lacks, Row};
use crate::keyed::{again, map_again, one};
use crate::members::elements;
use crate::read::characters;
use crate::scope::Times;
#[cfg(verus_keep_ghost)]
use crate::scope::time_of;
use crate::size::hold_line;
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of, tag_of};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::renames_of;

verus! {

/// The elements a value gives, where a map may give its entries.
pub open(crate) spec fn spread_of(v: Means, maps: Maps) -> Seq<Means> {
    match v {
        Means::Missing => Seq::empty(),
        Means::Map(r) => if maps is Entries {
            r.map_values(|x: (Text, Means)| Means::Map(seq![x]))
        } else {
            seq![v]
        },
        _ => listed(v),
    }
}

/// Some lists, to the definition.
pub open(crate) spec fn lists_of(of: Seq<Vec<Value>>) -> Seq<Seq<Means>> {
    of.map_values(|x: Vec<Value>| values_of(x))
}

/// The columns that the element with this number gives.
pub open(crate) spec fn at_place(
    columns: Seq<(Text, Text)>,
    lists: Seq<Seq<Means>>,
    i: int,
) -> Record {
    Seq::new(
        columns.len(),
        |c: int|
            (
                columns[c].1,
                if i < lists[c].len() {
                    means_one(lists[c][i])
                } else {
                    Means::Missing
                },
            ),
    )
}

/// The row that the element with this number gives.
pub open(crate) spec fn spread_row(
    t: Tuple,
    columns: Seq<(Text, Text)>,
    lists: Seq<Seq<Means>>,
    index: Option<Text>,
    i: int,
) -> Tuple {
    let row = over(t.row, at_place(columns, lists, i));
    Tuple {
        row: match index {
            Some(name) => with(row, name, Means::Int(i)),
            None => row,
        },
        ..t
    }
}

/// How many rows a row gives.
pub open(crate) spec fn how_many(
    lists: Seq<Seq<Means>>,
    all_missing: bool,
    missing: DropKeep,
    empty: DropKeep,
) -> nat {
    if longest(lists) == 0 && (if all_missing {
        missing is Keep
    } else {
        empty is Keep
    }) {
        1
    } else {
        longest(lists)
    }
}

/// `expand` of a row, over its lists.
proof fn lemma_expanded(
    t: Tuple,
    columns: Seq<(Text, Text)>,
    index: Option<Text>,
    missing: DropKeep,
    empty: DropKeep,
    maps: Maps,
    values: Seq<Means>,
    lists: Seq<Seq<Means>>,
)
    requires
        values == columns.map_values(|c: (Text, Text)| means_one(column(Means::Map(t.row), c.0))),
        lists == values.map_values(|v: Means| spread_of(v, maps)),
    ensures
        expanded(t, columns, index, missing, empty, maps) == Seq::new(
            how_many(
                lists,
                forall|i: int| 0 <= i < values.len() ==> (#[trigger] values[i]) is Missing,
                missing,
                empty,
            ),
            |i: int| spread_row(t, columns, lists, index, i),
        ),
{
    let direct = values.map_values(
        |v: Means|
            match v {
                Means::Missing => Seq::empty(),
                Means::Map(r) => if maps is Entries {
                    r.map_values(|x: (Text, Means)| Means::Map(seq![x]))
                } else {
                    seq![v]
                },
                _ => listed(v),
            },
    );
    assert(direct =~= lists);
    let all = expanded(t, columns, index, missing, empty, maps);
    let ours = Seq::new(
        how_many(
            lists,
            forall|i: int| 0 <= i < values.len() ==> (#[trigger] values[i]) is Missing,
            missing,
            empty,
        ),
        |i: int| spread_row(t, columns, lists, index, i),
    );
    assert(all.len() == ours.len());
    assert forall|i: int| 0 <= i < all.len() implies all[i] == ours[i] by {
        assert(Seq::new(
            columns.len(),
            |c: int|
                (
                    columns[c].1,
                    if i < lists[c].len() {
                        means_one(lists[c][i])
                    } else {
                        Means::Missing
                    },
                ),
        ) =~= at_place(columns, lists, i));
    }
    assert(all =~= ours);
}

} // verus!

/// The elements a value gives.
#[verus_spec(r =>
    ensures
        values_of(r) == spread_of(value_of(*v), maps),
)]
#[expect(
    clippy::vec_init_then_push,
    reason = "Verus has no specification for `vec!`"
)]
fn spread(v: &Value, maps: Maps) -> Vec<Value> {
    match v {
        Value::Missing => {
            let none: Vec<Value> = Vec::new();
            proof! { assert(values_of(none) =~= Seq::empty()); }
            none
        }
        Value::Map(all) if matches!(maps, Maps::Entries) => {
            let mut out: Vec<Value> = Vec::with_capacity(all.len());
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= all@.len(),
                    out@.len() == i,
                    forall|k: int| 0 <= k < i ==> value_of(#[trigger] out@[k]) == Means::Map(
                        seq![record_of(*all)[k]],
                    ),
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                let mut entry: Row = Vec::new();
                entry.push((all[i].0.clone(), again(&all[i].1)));
                proof! { assert(record_of(entry) =~= seq![record_of(*all)[i as int]]); }
                out.push(Value::Map(entry));
                i += 1;
            }
            proof! { assert(values_of(out) =~= spread_of(value_of(*v), maps)); }
            out
        }
        _ => elements(v),
    }
}

/// The length of the longest of some lists.
#[verus_spec(r =>
    ensures
        r == longest(lists_of(of@)),
)]
fn length(of: &Vec<Vec<Value>>) -> usize {
    let mut most: usize = 0;
    let mut i: usize = 0;
    proof_decl! { let ghost all = lists_of(of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == lists_of(of@),
            most == longest(all.take(i as int)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! {
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == values_of(of@[i as int]));
            assert(values_of(of@[i as int]).len() == of@[i as int]@.len());
        }
        if most < of[i].len() {
            most = of[i].len();
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    most
}

/// "One row per element of a list column", of one row.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => lines_of(r@) == expanded(
                line_of(*of),
                renames_of(*columns),
                tag_of(*index),
                missing,
                empty,
                maps,
            ),
            Err(why) => why == Ended::Lacks(Lacks::Range),
        },
)]
pub(crate) fn expand_row(
    of: &Line,
    columns: &Vec<(String, String)>,
    index: &Option<String>,
    missing: DropKeep,
    empty: DropKeep,
    maps: Maps,
) -> Result<Vec<Line>, Ended> {
    let mut lists: Vec<Vec<Value>> = Vec::with_capacity(columns.len());
    let mut all_missing = true;
    let mut c: usize = 0;
    proof_decl! {
        let ghost t = line_of(*of);
        let ghost names = renames_of(*columns);
        let ghost values = names.map_values(|c: (Text, Text)| means_one(column(Means::Map(t.row), c.0)));
        let ghost wanted = values.map_values(|v: Means| spread_of(v, maps));
        let ghost tag = tag_of(*index);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            c <= columns@.len(),
            lists@.len() == c,
            t == line_of(*of),
            names == renames_of(*columns),
            values == names.map_values(|c: (Text, Text)| means_one(column(Means::Map(t.row), c.0))),
            wanted == values.map_values(|v: Means| spread_of(v, maps)),
            forall|k: int| 0 <= k < c ==> values_of(#[trigger] lists@[k]) == wanted[k],
            all_missing == forall|k: int| 0 <= k < c ==> (#[trigger] values[k]) is Missing,
        decreases columns@.len() - c,
    ))]
    while c < columns.len() {
        let v = column_of_row(&of.row, characters(columns[c].0.as_str()).as_slice());
        // "A column whose value is a list of one reads as that value."
        let v = one(&v);
        proof! {
            assert(names[c as int] == (columns@[c as int].0@, columns@[c as int].1@));
            assert(values[c as int] == value_of(*v));
        }
        if !matches!(v, Value::Missing) {
            all_missing = false;
        }
        lists.push(spread(v, maps));
        c += 1;
    }
    proof! {
        assert(lists_of(lists@) =~= wanted);
        lemma_expanded(t, names, tag, missing, empty, maps, values, wanted);
    }
    let mut many = length(&lists);
    let stays = if all_missing { missing } else { empty };
    if many == 0 && matches!(stays, DropKeep::Keep) {
        many = 1;
    }
    let mut out: Vec<Line> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= many,
            out@.len() == i,
            lists@.len() == columns@.len(),
            lists_of(lists@) == wanted,
            t == line_of(*of),
            names == renames_of(*columns),
            tag == tag_of(*index),
            forall|k: int| 0 <= k < i ==> line_of(#[trigger] out@[k]) == spread_row(
                t,
                names,
                wanted,
                tag,
                k,
            ),
        decreases many - i,
    ))]
    while i < many {
        let mut row = place_row(&of.row, columns, &lists, i);
        if let Some(name) = index {
            let Ok(nth) = i64::try_from(i) else {
                return Err(Ended::Lacks(Lacks::Range));
            };
            set(&mut row, name.clone(), Value::Int(nth));
        }
        let behind = of.behind.again();
        out.push(Line::new(row, behind));
        i += 1;
    }
    proof! {
        assert(lines_of(out@) =~= expanded(t, names, tag, missing, empty, maps));
    }
    Ok(out)
}

/// A row with the elements of its lists at one place.
#[verus_spec(r =>
    requires
        lists@.len() == columns@.len(),
    ensures
        record_of(r) == over(
            record_of(*row),
            at_place(renames_of(*columns), lists_of(lists@), i as int),
        ),
)]
fn place_row(row: &Row, columns: &Vec<(String, String)>, lists: &Vec<Vec<Value>>, i: usize) -> Row {
    let mut out = map_again(row);
    let mut c: usize = 0;
    proof_decl! { let ghost new = at_place(renames_of(*columns), lists_of(lists@), i as int); }
    proof! { assert(over(record_of(*row), new.take(0)) == record_of(*row)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            c <= columns@.len(),
            lists@.len() == columns@.len(),
            new == at_place(renames_of(*columns), lists_of(lists@), i as int),
            new.len() == columns@.len(),
            record_of(out) == over(record_of(*row), new.take(c as int)),
        decreases columns@.len() - c,
    ))]
    while c < columns.len() {
        proof! {
            assert(new.take(c + 1).drop_last() =~= new.take(c as int));
            assert(new.take(c + 1).last() == new[c as int]);
            assert(lists_of(lists@)[c as int] == values_of(lists@[c as int]));
            assert(values_of(lists@[c as int]).len() == lists@[c as int]@.len());
        }
        let v = if i < lists[c].len() {
            again(one(&lists[c][i]))
        } else {
            Value::Missing
        };
        set(&mut out, columns[c].1.clone(), v);
        c += 1;
    }
    proof! { assert(new.take(c as int) =~= new); }
    out
}

verus! {

/// Whether a window is judged: "`drop` for a language that does not judge a
/// window that reaches past what the run reads."
pub open(crate) spec fn is_judged(
    start: int,
    size: int,
    partial: DropKeep,
    run: (Option<int>, Option<int>),
) -> bool {
    partial is Keep || ((run.0 matches Some(s) ==> s <= start) && (run.1 matches Some(e) ==> start
        + size <= e))
}

/// A row with a window's start and end.
pub open(crate) spec fn in_window(t: Tuple, start: int, size: int, names: (Text, Text)) -> Tuple {
    Tuple {
        row: with(with(t.row, names.0, Means::Time(start)), names.1, Means::Time(start + size)),
        ..t
    }
}

/// The starts of the windows that hold a time.
pub open(crate) spec fn starts_at(moment: int, size: int, step: int, origin: int) -> Seq<int> {
    let (low, high) = (down(moment - size - origin, step) + 1, down(moment - origin, step));
    Seq::new(
        if high < low {
            0
        } else {
            (high - low + 1) as nat
        },
        |k: int| origin + (low + k) * step,
    )
}

/// The rows a row whose time this is gives.
pub open(crate) spec fn hopped(
    t: Tuple,
    v: Means,
    size: int,
    step: int,
    origin: int,
    partial: DropKeep,
    run: (Option<int>, Option<int>),
    names: (Text, Text),
) -> Table {
    match means_one(v) {
        Means::Time(moment) if step > 0 && size > 0 => starts_at(moment, size, step, origin).filter(
            |start: int| is_judged(start, size, partial, run),
        ).map_values(|start: int| in_window(t, start, size, names)),
        _ => Seq::empty(),
    }
}

} // verus!

verus! {

/// Where the points of a grid between two of its own lie.
proof fn lemma_grid(moment: int, size: int, origin: int, step: int, k: int)
    requires
        step > 0,
        down(moment - size - origin, step) < k <= down(moment - origin, step),
    ensures
        moment - size < origin + k * step <= moment,
{
    let (a, b) = (moment - size - origin, moment - origin);
    assert(b - step < (b / step) * step <= b) by (nonlinear_arith)
        requires
            step > 0,
    ;
    assert(a < (a / step + 1) * step) by (nonlinear_arith)
        requires
            step > 0,
    ;
    assert(k * step <= (b / step) * step) by (nonlinear_arith)
        requires
            step > 0,
            k <= b / step,
    ;
    assert((a / step + 1) * step <= k * step) by (nonlinear_arith)
        requires
            step > 0,
            a / step + 1 <= k,
    ;
}

} // verus!

/// A quotient, rounded down.
#[verus_spec(r =>
    requires
        d > 0,
        -0x8_0000_0000_0000_0000 < n < 0x8_0000_0000_0000_0000,
    ensures
        r == down(n as int, d as int),
        -0x8_0000_0000_0000_0001 < r < 0x8_0000_0000_0000_0000,
)]
pub(crate) fn floored(n: i128, d: i128) -> i128 {
    proof! {
        let m = if n < 0 { -n - 1 } else { n as int };
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(m, d as int);
        vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(m, 1, d as int);
        if n < 0 {
            let (q, r) = (m / d as int, m % d as int);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(m, d as int);
            assert(n == (-q - 1) * d + (d - 1 - r)) by (nonlinear_arith)
                requires
                    m == d * q + r,
                    m == -n - 1,
            ;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                n as int,
                d as int,
                -q - 1,
                d - 1 - r,
            );
        }
    }
    if n >= 0 { n / d } else { -((-n - 1) / d) - 1 }
}

/// The grid a `hop` goes by.
#[verus_verify]
#[derive(Clone, Copy)]
pub(crate) struct Grid {
    /// How long a window is.
    pub(crate) size: i64,
    /// How far apart they start.
    pub(crate) step: i64,
    /// A point of it.
    pub(crate) origin: i64,
    /// Whether a window that reaches past what the run reads stays.
    pub(crate) partial: DropKeep,
}

/// "One row per window […] that holds the row's time", of one row.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => lines_of(r@) == hopped(
                line_of(*of),
                value_of(*v),
                grid.size as int,
                grid.step as int,
                grid.origin as int,
                grid.partial,
                (time_of(times.start), time_of(times.end)),
                (names.0@, names.1@),
            ),
            Err(why) => why == Ended::Lacks(Lacks::Range) || why == Ended::Lacks(Lacks::Budget) || why
                == Ended::Lacks(Lacks::Depth),
        },
)]
pub(crate) fn hop_row(
    of: &Line,
    v: &Value,
    grid: Grid,
    times: Times,
    names: (&str, &str),
    budget: &Budget,
) -> Result<Vec<Line>, Ended> {
    let mut out: Vec<Line> = Vec::new();
    proof! { assert(lines_of(out@) =~= Seq::empty()); }
    let Value::Time(moment) = one(v) else {
        return Ok(out);
    };
    if grid.step <= 0 || grid.size <= 0 {
        return Ok(out);
    }
    let (size, step, origin) = (
        i128::from(grid.size),
        i128::from(grid.step),
        i128::from(grid.origin),
    );
    let since = i128::from(*moment) - origin;
    let low = floored(since - size, step) + 1;
    let high = floored(since, step);
    let mut k = low;
    proof_decl! {
        let ghost t = line_of(*of);
        let ghost run = (time_of(times.start), time_of(times.end));
        let ghost all = starts_at(*moment as int, size as int, step as int, origin as int);
        let ghost judged = |start: int| is_judged(start, size as int, grid.partial, run);
        let ghost made = |start: int| in_window(t, start, size as int, (names.0@, names.1@));
    }
    proof! {
        reveal(Seq::filter);
        assert(all.take(0).filter(judged).map_values(made) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            low <= k,
            k <= high + 1 || k == low,
            low == down(*moment - size - origin, step as int) + 1,
            high == down(*moment - origin, step as int),
            size == grid.size,
            step == grid.step,
            origin == grid.origin,
            step > 0,
            size > 0,
            t == line_of(*of),
            run == (time_of(times.start), time_of(times.end)),
            all == starts_at(*moment as int, size as int, step as int, origin as int),
            judged == |start: int| is_judged(start, size as int, grid.partial, run),
            made == |start: int| in_window(t, start, size as int, (names.0@, names.1@)),
            lines_of(out@) == all.take(k - low).filter(judged).map_values(made),
        decreases high + 1 - k,
    ))]
    while k <= high {
        budget.spend(1)?;
        proof! {
            reveal(Seq::filter);
            assert(all.take(k - low + 1).drop_last() =~= all.take(k - low));
            assert(all.take(k - low + 1).last() == origin + k * step);
            lemma_grid(*moment as int, size as int, origin as int, step as int, k as int);
        }
        let start = origin + k * step;
        let end = start + size;
        let begun = match times.start {
            Some(s) => i128::from(s) <= start,
            None => true,
        };
        let done = match times.end {
            Some(e) => end <= i128::from(e),
            None => true,
        };
        if matches!(grid.partial, DropKeep::Keep) || (begun && done) {
            let (Ok(start), Ok(end)) = (i64::try_from(start), i64::try_from(end)) else {
                return Err(Ended::Lacks(Lacks::Range));
            };
            budget.make(1)?;
            hold_line(budget, of, 1)?;
            let mut row = map_again(&of.row);
            set(&mut row, names.0.to_owned(), Value::Time(start));
            set(&mut row, names.1.to_owned(), Value::Time(end));
            let one = Line::new(row, of.behind.again());
            proof_decl! { let ghost was = out@; }
            out.push(one);
            proof! {
                assert(line_of(one) == made(start as int));
                assert(lines_of(out@) =~= lines_of(was).push(line_of(one)));
            }
        }
        proof! {
            assert(lines_of(out@) =~= all.take(k - low + 1).filter(judged).map_values(made));
        }
        k += 1;
    }
    proof! { assert(all.take(k - low) =~= all); }
    Ok(out)
}
