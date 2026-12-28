//! What each part of the lowering of a correlation says of the rows that a plan has, in the words
//! of `correlated`: which hit a row is, what the columns named `sigma:…` have, and what the plan
//! of a whole correlation finds.
//!
//! The rows of the rules come as tables, one for each entry of `rules`. Each table is read as its
//! [`Cut`], a hit for each element of the keys and of the counted values of a row; those of all
//! rules after one another are what `correlated` calls the hits.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, Table, Tuple, behind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{extreme, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::sequence::Who;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, in_order, one};
#[cfg(verus_keep_ghost)]
use opentide_sigma::rule::{Correlation, Word};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::correlated::{
    Hit, Rules, are_parts, are_read, as_a_number, as_counted, as_key, counted_for, counts,
    counts_values, fields_of, finds_near, inner, is_grouped, looks_near, meets_all, near, numbers,
    on_a_grid, once, one_event, one_value, read_for, same_hits, some_of, span, under, when,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Plan, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;

verus! {

/// What a term that names a column reads of a row.
pub open spec fn seen(row: Record, name: Text) -> Value {
    one(column(Value::Map(row), name))
}

/// The column of a key.
pub open spec fn by_column(field: Text) -> Text {
    "sigma::by::"@ + field
}

/// The column of a counted value.
pub open spec fn value_column(field: Text) -> Text {
    "sigma::value::"@ + field
}

/// The column with the number of an element of a counted value. A window may set any column named
/// `sigma::…`. This one has a single colon there, so it is still the same after the window.
pub open spec fn nth_column(field: Text) -> Text {
    "sigma:nth::"@ + field
}

/// Whether a column is one that a correlation sets, rather than a field.
pub open spec fn is_own(name: Text) -> bool {
    "sigma:"@.is_prefix_of(name)
}

/// Whether it is one that a window may set.
pub open spec fn is_made(name: Text) -> bool {
    "sigma::"@.is_prefix_of(name)
}

/// Whether two rows have the same but for such columns.
pub open spec fn same_fields(a: Record, b: Record) -> bool {
    forall|name: Text| !is_own(name) ==> #[trigger] seen(a, name) == seen(b, name)
}

/// Whether they have the same but for those of a window.
pub open spec fn same_but_made(a: Record, b: Record) -> bool {
    forall|name: Text| !is_made(name) ==> #[trigger] seen(a, name) == seen(b, name)
}

/// The hit that a row is, of the rule at place `n`: an event has its time and its fields; what
/// another correlation found has the times of its first and its last event, and the fields it
/// groups by under columns of their own.
pub open spec fn hit_of(rules: Rules, of: Correlation, n: int, t: Tuple) -> Hit {
    let who = Who::Events(t.behind);
    let id = seen(t.row, "$id"@);
    match inner(rules, of, n) {
        None => Hit {
            rule: n,
            who,
            id,
            first: seen(t.row, "$time"@),
            last: seen(t.row, "$time"@),
            fields: |field: Text| seen(t.row, field),
            key: |name: Text| 0,
            counted: |name: Text| 0,
        },
        Some(inner) => Hit {
            rule: n,
            who,
            id,
            first: seen(t.row, "sigma::first"@),
            last: seen(t.row, "sigma::last"@),
            fields: |field: Text|
                if is_named(inner.group_by@, field) {
                    seen(t.row, by_column(field))
                } else {
                    seen(t.row, field)
                },
            key: |name: Text| 0,
            counted: |name: Text| 0,
        },
    }
}

/// Whether a text is one of some words.
pub open spec fn is_named(words: Seq<Word>, name: Text) -> bool {
    exists|i: int| 0 <= i < words.len() && (#[trigger] words[i]).text@ == name
}

/// The hits that some rows of one rule are.
pub open spec fn hits_of(rules: Rules, of: Correlation, n: int, rows: Table) -> Seq<Hit> {
    rows.map_values(|t: Tuple| hit_of(rules, of, n, t))
}

/// Whether a value is a time, and not one so early that its time frame starts before all times
/// that can be written: those start in the year 1677.
pub open spec fn is_time(of: Correlation, v: Value) -> bool {
    v matches Value::Time(t) && i64::MIN + span(of)->0 <= t <= i64::MAX
}

/// Whether a row is of something that happened: an event, or a correlation of events, stands
/// behind it and it has its times. A row that a box puts in may be none.
pub open spec fn happened(rules: Rules, of: Correlation, n: int, t: Tuple) -> bool {
    let hit = hit_of(rules, of, n, t);
    &&& in_order(t.row)
    &&& t.behind != Set::<Text>::empty()
    &&& is_time(of, hit.first)
    &&& is_time(of, hit.last)
}

/// Whether all rows of the rules are.
pub open spec fn all_happened(rules: Rules, of: Correlation, tabs: Seq<Table>) -> bool {
    &&& tabs.len() == of.rules@.len()
    &&& forall|n: int, i: int|
        0 <= n < tabs.len() && 0 <= i < tabs[n].len() ==> happened(
            rules,
            of,
            n,
            #[trigger] tabs[n][i],
        )
}

// ---- the columns that the rows of each rule are given: `given.rs` ----
/// Whether a rule of the correlation is one itself.
pub open spec fn nests(rules: Rules, of: Correlation) -> bool {
    exists|n: int| 0 <= n < of.rules@.len() && #[trigger] inner(rules, of, n) is Some
}

/// The column that has when a row happened.
pub open spec fn time_column(rules: Rules, of: Correlation) -> Text {
    if nests(rules, of) {
        "sigma::time"@
    } else {
        "$time"@
    }
}

/// Whether a row has, under the names that the nodes of a correlation read, what they are of its
/// hit.
pub open spec fn prepared(e: Env, rules: Rules, of: Correlation, hit: Hit, row: Record) -> bool {
    let kind = of.kind->0.text@;
    &&& in_order(row)
    &&& forall|i: int|
        0 <= i < of.group_by@.len() ==> seen(row, by_column((#[trigger] of.group_by@[i]).text@))
            == as_key(e, rules, of, of.group_by@[i], hit)
    &&& forall|i: int|
        0 <= i < fields_of(of).len() ==> seen(
            row,
            value_column((#[trigger] fields_of(of)[i]).text@),
        ) == if kind == "value_count"@ {
            as_counted(e, rules, of, fields_of(of)[i], hit)
        } else {
            as_a_number(e, under(e, rules, of, fields_of(of)[i], hit))
        }
    &&& counts_values(of) ==> forall|i: int|
        0 <= i < fields_of(of).len() ==> seen(row, nth_column((#[trigger] fields_of(of)[i]).text@))
            == Value::Int((hit.counted)(fields_of(of)[i].text@))
    &&& near(kind) ==> seen(row, "sigma::rule"@) == Value::Int(hit.rule)
    &&& seen(row, "$id"@) == hit.id
    &&& seen(row, time_column(rules, of)) == when(e, hit)
}

/// What the rows of one rule are read as: one with each element of its keys and counted values.
pub ghost struct Cut {
    /// The hits.
    pub parts: Seq<Hit>,
    /// Which of the rows each is of.
    pub from: Seq<int>,
}

/// Whether a rule's rows are read as this.
pub open spec fn is_cut(
    e: Env,
    rules: Rules,
    of: Correlation,
    n: int,
    rows: Table,
    cut: Cut,
) -> bool {
    are_parts(e, rules, of, hits_of(rules, of, n, rows), cut.parts, cut.from)
}

/// Whether the rows of `to` are those of `from`, a rule's, cut so and with these columns.
pub open spec fn prepares_as(
    e: Env,
    rules: Rules,
    of: Correlation,
    from: Table,
    to: Table,
    cut: Cut,
) -> bool {
    &&& to.len() == cut.parts.len()
    &&& forall|j: int|
        0 <= j < to.len() ==> {
            &&& (#[trigger] to[j]).behind == from[cut.from[j]].behind
            &&& same_fields(from[cut.from[j]].row, to[j].row)
            &&& prepared(e, rules, of, cut.parts[j], to[j].row)
        }
}

/// Whether there is such a cut.
pub open spec fn prepares(
    e: Env,
    rules: Rules,
    of: Correlation,
    n: int,
    from: Table,
    to: Table,
) -> bool {
    exists|cut: Cut| #[trigger]
        is_cut(e, rules, of, n, from, cut) && prepares_as(e, rules, of, from, to, cut)
}

/// Whether a table is that of the plan `q` of the rule at place `n`, so prepared.
pub open spec fn has_columns(
    rules: Rules,
    of: Correlation,
    n: int,
    w: World,
    q: means::Plan,
    made: Fate<Table>,
) -> bool {
    exists|below: Scope|
        match #[trigger] table(w, q, below) {
            Err(stop) => made == Err::<Table, Stop>(stop),
            Ok(from) => made matches Ok(to) && ((forall|i: int|
                0 <= i < from.len() ==> happened(rules, of, n, #[trigger] from[i])) ==> prepares(
                w.env,
                rules,
                of,
                n,
                from,
                to,
            )),
        }
}

/// Whether a plan has such a table, wherever it stands.
pub open spec fn gives_columns(
    rules: Rules,
    of: Correlation,
    n: int,
    q: means::Plan,
    p: means::Plan,
) -> bool {
    forall|w: World, at: Scope| has_columns(rules, of, n, w, q, #[trigger] table(w, p, at))
}

/// Whether some drafts are those of the rules' plans, each so prepared.
pub open spec fn all_give_columns(
    rules: Rules,
    of: Correlation,
    inputs: Seq<Plan>,
    made: Seq<Plan>,
) -> bool {
    &&& made.len() == inputs.len()
    &&& made.len() == of.rules@.len()
    &&& forall|n: int, p: means::Plan|
        0 <= n < made.len() && #[trigger] says_plan(made[n].formal(), p) ==> exists|q: means::Plan|
         #[trigger]
            says_plan(inputs[n].formal(), q) && gives_columns(rules, of, n, q, p)
}

// ---- the rows that are read: `once.rs` ----
/// A value in a list, and the empty list where there is none: a key that every row has.
pub open spec fn held(v: Value) -> Value {
    Value::List(present(seq![v]))
}

/// Whether two rows have the same event, group and values.
pub open spec fn have_the_same(of: Correlation, a: Record, b: Record) -> bool {
    &&& one_event(seen(a, "$id"@), seen(b, "$id"@))
    &&& forall|i: int|
        0 <= i < of.group_by@.len() ==> same_under(
            by_column((#[trigger] of.group_by@[i]).text@),
            a,
            b,
        )
    &&& forall|i: int|
        0 <= i < fields_of(of).len() ==> same_under(
            value_column((#[trigger] fields_of(of)[i]).text@),
            a,
            b,
        )
}

/// Whether two rows have one value, or both none, in a column.
pub open spec fn same_under(name: Text, a: Record, b: Record) -> bool {
    one_value(held(seen(a, name)), held(seen(b, name)))
}

/// Which of some rows have the same.
pub open spec fn same_rows_of(of: Correlation, rows: Table) -> spec_fn(int, int) -> bool {
    |i: int, j: int| have_the_same(of, rows[i].row, rows[j].row)
}

/// Whether a table has the rows of `q` that a correlation reads.
pub open spec fn has_once(
    rules: Rules,
    of: Correlation,
    w: World,
    q: means::Plan,
    made: Fate<Table>,
) -> bool {
    exists|below: Scope|
        match #[trigger] table(w, q, below) {
            Err(stop) => made == Err::<Table, Stop>(stop),
            Ok(rows) => made matches Ok(out) && exists|left: Seq<int>| #[trigger]
                are_read(once(w.env, of), rows.len(), same_rows_of(of, rows), left) && out
                    == rows_of(rows, left),
        }
}

/// Whether a plan has such a table, wherever it stands.
pub open spec fn reads_once(rules: Rules, of: Correlation, q: means::Plan, p: means::Plan) -> bool {
    forall|w: World, at: Scope| has_once(rules, of, w, q, #[trigger] table(w, p, at))
}

// ---- the aggregates beside each row: `windows.rs` ----
/// The column of an aggregate that the product in this environment reads.
pub open spec fn read_column(e: Env, name: Text) -> Text {
    if on_a_grid(e) {
        name + "::fixed"@
    } else {
        name
    }
}

/// Whether a time is that of the first of the hits that are counted for one.
pub open spec fn is_first(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    i: int,
    v: Value,
) -> bool {
    &&& exists|j: int| #[trigger] counted_for(e, rules, of, hits, i, j) && when(e, hits[j]) == v
    &&& forall|j: int| #[trigger]
        counted_for(e, rules, of, hits, i, j) ==> (when(e, hits[j]) matches Value::Time(t)
            && v matches Value::Time(first) && first <= t)
}

/// Whether a row that a correlation gives to another one that names it has what that one reads:
/// its keys, and the times of its first and its last event.
pub open spec fn is_marked(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    i: int,
    row: Record,
) -> bool {
    &&& forall|k: int|
        0 <= k < of.group_by@.len() ==> seen(row, by_column((#[trigger] of.group_by@[k]).text@))
            == as_key(e, rules, of, of.group_by@[k], hits[i])
    &&& seen(row, "sigma::last"@) == when(e, hits[i])
    &&& is_first(e, rules, of, hits, i, seen(row, "sigma::first"@))
}

/// Which of the readings of a count the product takes: only several fields of a `value_count` have
/// more than one.
pub open spec fn reading(e: Env, of: Correlation) -> int {
    if fields_of(of).len() > 1 {
        super::super::correlated::choice(e, "value_fields"@, 3)
    } else {
        0
    }
}

/// Whether a row has the numbers of a hit in the columns `names`, one list for each reading.
pub open spec fn has_numbers(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    i: int,
    row: Record,
    names: Seq<Seq<Text>>,
) -> bool {
    let read = names[reading(e, of)];
    exists|order: Seq<int>| #[trigger]
        read_for(e, rules, of, hits, i, order) && {
            let all = numbers(e, rules, of, hits, order);
            &&& all.len() == read.len()
            &&& forall|k: int|
                0 <= k < read.len() ==> seen(row, read_column(e, #[trigger] read[k])) == all[k]
                    && is_a_number(all[k])
        }
}

/// How many readings of a count there are.
pub open spec fn readings(of: Correlation) -> nat {
    if fields_of(of).len() > 1 {
        3
    } else {
        1
    }
}

/// Whether the rows of `out` are those of `rows` that have a group, each once, with the numbers of
/// its hit.
pub open spec fn has_all_numbers(
    e: Env,
    rules: Rules,
    of: Correlation,
    inner: bool,
    hits: Seq<Hit>,
    rows: Table,
    out: Table,
    which: Seq<int>,
    names: Seq<Seq<Text>>,
) -> bool {
    &&& which.no_duplicates()
    &&& which.len() == out.len()
    &&& forall|i: int| #[trigger]
        which.contains(i) <==> 0 <= i < rows.len() && is_grouped(e, rules, of, hits[i])
    &&& forall|k: int|
        0 <= k < out.len() ==> {
            let i = #[trigger] which[k];
            &&& out[k].behind == rows[i].behind
            &&& in_order(out[k].row)
            &&& same_but_made(rows[i].row, out[k].row)
            &&& has_numbers(e, rules, of, hits, i, out[k].row, names)
            &&& inner ==> is_marked(e, rules, of, hits, i, out[k].row)
        }
}

/// Whether each row of a table has the columns of its hit.
pub open spec fn all_prepared(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Hit>,
    rows: Table,
) -> bool {
    &&& hits.len() == rows.len()
    &&& forall|i: int|
        0 <= i < rows.len() ==> {
            &&& prepared(e, rules, of, #[trigger] hits[i], rows[i].row)
            &&& is_time(of, hits[i].first)
            &&& is_time(of, hits[i].last)
        }
}

/// Whether a table has the rows of `q`, whatever hits these are, with the numbers of each.
pub open spec fn has_the_numbers(
    rules: Rules,
    of: Correlation,
    inner: bool,
    w: World,
    q: means::Plan,
    made: Fate<Table>,
    names: Seq<Seq<Text>>,
) -> bool {
    exists|below: Scope|
        match #[trigger] table(w, q, below) {
            Err(stop) => made == Err::<Table, Stop>(stop),
            Ok(rows) => made matches Ok(out) && forall|hits: Seq<Hit>| #[trigger]
                all_prepared(w.env, rules, of, hits, rows) ==> exists|which: Seq<int>| #[trigger]
                    has_all_numbers(w.env, rules, of, inner, hits, rows, out, which, names),
        }
}

/// Whether a plan has such a table, wherever it stands.
pub open spec fn gives_numbers(
    rules: Rules,
    of: Correlation,
    inner: bool,
    q: means::Plan,
    p: means::Plan,
    names: Seq<Seq<Text>>,
) -> bool {
    forall|w: World, at: Scope|
        has_the_numbers(rules, of, inner, w, q, #[trigger] table(w, p, at), names)
}

// ---- the rows at which the condition holds: `meets.rs` ----
/// Whether a value is a number, or none.
pub open spec fn is_a_number(v: Value) -> bool {
    v is Int || v is Real || v is Missing
}

/// Whether the numbers of a row meet the condition.
pub open spec fn passes(e: Env, of: Correlation, row: Record, names: Seq<Seq<Text>>) -> bool {
    let read = names[reading(e, of)];
    forall|k: int|
        0 <= k < read.len() ==> meets_all(
            seen(row, read_column(e, #[trigger] read[k])),
            of.condition->0,
        )
}

/// Whether the columns that are read have numbers.
pub open spec fn can_compare(e: Env, of: Correlation, row: Record, names: Seq<Seq<Text>>) -> bool {
    let read = names[reading(e, of)];
    forall|k: int|
        0 <= k < read.len() ==> is_a_number(seen(row, read_column(e, #[trigger] read[k])))
}

/// Whether `out` has the rows at the places `kept`, those of `rows` that meet the condition.
pub open spec fn keeps(
    e: Env,
    of: Correlation,
    rows: Table,
    out: Table,
    kept: Seq<int>,
    names: Seq<Seq<Text>>,
) -> bool {
    &&& kept.no_duplicates()
    &&& kept.len() == out.len()
    &&& forall|i: int| #[trigger]
        kept.contains(i) <==> 0 <= i < rows.len() && passes(e, of, rows[i].row, names)
    &&& forall|k: int| 0 <= k < out.len() ==> #[trigger] out[k] == rows[kept[k]]
}

/// Whether a table has the rows of `q` that meet the condition.
pub open spec fn has_what_passes(
    of: Correlation,
    w: World,
    q: means::Plan,
    made: Fate<Table>,
    names: Seq<Seq<Text>>,
) -> bool {
    exists|below: Scope|
        match #[trigger] table(w, q, below) {
            Err(stop) => made == Err::<Table, Stop>(stop),
            Ok(rows) => (forall|i: int|
                0 <= i < rows.len() ==> can_compare(w.env, of, (#[trigger] rows[i]).row, names))
                ==> (made matches Ok(out) && exists|kept: Seq<int>| #[trigger]
                keeps(w.env, of, rows, out, kept, names)),
        }
}

/// Whether a plan has such a table, wherever it stands.
pub open spec fn gives_what_passes(
    of: Correlation,
    q: means::Plan,
    p: means::Plan,
    names: Seq<Seq<Text>>,
) -> bool {
    forall|w: World, at: Scope| has_what_passes(of, w, q, #[trigger] table(w, p, at), names)
}

// ---- the rows of the first element: `firsts` in `meets.rs` ----
/// Whether a row is one of the first element of each counted value.
pub open spec fn is_first_row(of: Correlation, row: Record) -> bool {
    forall|i: int|
        0 <= i < fields_of(of).len() ==> seen(row, nth_column((#[trigger] fields_of(of)[i]).text@))
            == Value::Int(0)
}

/// Whether the columns that number the elements have numbers.
pub open spec fn is_numbered(of: Correlation, row: Record) -> bool {
    forall|i: int|
        0 <= i < fields_of(of).len() ==> seen(
            row,
            nth_column((#[trigger] fields_of(of)[i]).text@),
        ) is Int
}

/// Whether `out` has the rows at the places `kept`, those of `rows` of a first element.
pub open spec fn keeps_first(of: Correlation, rows: Table, out: Table, kept: Seq<int>) -> bool {
    &&& kept.no_duplicates()
    &&& kept.len() == out.len()
    &&& forall|i: int| #[trigger]
        kept.contains(i) <==> 0 <= i < rows.len() && is_first_row(of, rows[i].row)
    &&& forall|k: int| 0 <= k < out.len() ==> #[trigger] out[k] == rows[kept[k]]
}

/// Whether a table has the rows of `q` that are.
pub open spec fn has_firsts(of: Correlation, w: World, q: means::Plan, made: Fate<Table>) -> bool {
    exists|below: Scope|
        match #[trigger] table(w, q, below) {
            Err(stop) => made == Err::<Table, Stop>(stop),
            Ok(rows) => (forall|i: int|
                0 <= i < rows.len() ==> is_numbered(of, (#[trigger] rows[i]).row)) ==> (
            made matches Ok(out) && exists|kept: Seq<int>| #[trigger]
                keeps_first(of, rows, out, kept)),
        }
}

/// Whether a plan has such a table, wherever it stands.
pub open spec fn gives_firsts(of: Correlation, q: means::Plan, p: means::Plan) -> bool {
    forall|w: World, at: Scope| has_firsts(of, w, q, #[trigger] table(w, p, at))
}

// ---- a whole correlation: `correlation.rs` ----
/// Whether a table is what a correlation that counts finds in the rows of its rules.
pub open spec fn is_counted(
    e: Env,
    rules: Rules,
    of: Correlation,
    inner: bool,
    rows: Table,
    hits: Seq<Hit>,
    out: Table,
    found: Seq<int>,
) -> bool {
    &&& counts(e, rules, of, hits, found)
    &&& found.len() == out.len()
    &&& forall|k: int|
        0 <= k < out.len() ==> {
            let i = #[trigger] found[k];
            &&& out[k].behind == rows[i].behind
            &&& in_order(out[k].row)
            &&& same_fields(rows[i].row, out[k].row)
            &&& inner ==> is_marked(e, rules, of, hits, i, out[k].row)
        }
}

/// The same, whichever hits it finds.
pub open spec fn is_counted_in(
    e: Env,
    rules: Rules,
    of: Correlation,
    inner: bool,
    rows: Table,
    hits: Seq<Hit>,
    out: Table,
) -> bool {
    exists|found: Seq<int>| #[trigger] is_counted(e, rules, of, inner, rows, hits, out, found)
}

/// The rows of an occurrence.
pub open spec fn rows_of(rows: Table, one: Seq<int>) -> Table {
    one.map_values(|i: int| rows[i])
}

/// When the hits of an occurrence were.
pub open spec fn times_of(e: Env, hits: Seq<Hit>, one: Seq<int>) -> Seq<Value> {
    one.map_values(|i: int| when(e, hits[i]))
}

/// Whether a table is what a correlation finds that looks for events near each other.
pub open spec fn is_near_each_other(
    e: Env,
    rules: Rules,
    of: Correlation,
    inner: bool,
    rows: Table,
    hits: Seq<Hit>,
    out: Table,
    found: Seq<Seq<int>>,
) -> bool {
    &&& finds_near(e, rules, of, hits, found)
    &&& found.len() == out.len()
    &&& forall|k: int|
        0 <= k < out.len() ==> {
            let one = #[trigger] found[k];
            &&& out[k].behind == behind(rows_of(rows, one))
            &&& in_order(out[k].row)
            &&& inner ==> {
                &&& forall|g: int|
                    0 <= g < of.group_by@.len() ==> seen(
                        out[k].row,
                        by_column((#[trigger] of.group_by@[g]).text@),
                    ) == as_key(e, rules, of, of.group_by@[g], hits[one[0]])
                &&& seen(out[k].row, "sigma::first"@) == extreme(times_of(e, hits, one), false)
                &&& seen(out[k].row, "sigma::last"@) == extreme(times_of(e, hits, one), true)
            }
        }
}

/// Whether the rows of some tables, one for each rule, have the columns of these hits.
pub open spec fn all_lined_up(
    e: Env,
    rules: Rules,
    of: Correlation,
    hits: Seq<Seq<Hit>>,
    tabs: Seq<Table>,
) -> bool {
    &&& tabs.len() == of.rules@.len()
    &&& hits.len() == tabs.len()
    &&& forall|n: int|
        0 <= n < tabs.len() ==> all_prepared(e, rules, of, #[trigger] hits[n], tabs[n])
    &&& forall|n: int, i: int|
        0 <= n < tabs.len() && 0 <= i < tabs[n].len() ==> {
            &&& (#[trigger] hits[n][i]).rule == n
            &&& hits[n][i].who == Who::Events(tabs[n][i].behind)
            &&& tabs[n][i].behind != Set::<Text>::empty()
        }
}

/// Whether a plan finds the occurrences in the rows of the steps' plans `qs`: `sequence.rs`.
pub open spec fn gives_occurrences(
    rules: Rules,
    of: Correlation,
    inner: bool,
    qs: Seq<means::Plan>,
    p: means::Plan,
) -> bool {
    forall|w: World, at: Scope|
        match #[trigger] table(w, p, at) {
            Err(stop) => one_stops(w, qs, stop),
            Ok(out) => exists|tabs: Seq<Table>| #[trigger]
                are_tables(w, qs, tabs) && forall|hits: Seq<Seq<Hit>>| #[trigger]
                    all_lined_up(w.env, rules, of, hits, tabs) ==> exists|found: Seq<Seq<int>>|
                     #[trigger]
                        is_near_each_other(
                            w.env,
                            rules,
                            of,
                            inner,
                            tabs.flatten(),
                            hits.flatten(),
                            out,
                            found,
                        ),
        }
}

/// Whether a table is what a correlation finds in some rows, each read as its hit.
pub open spec fn is_found_in(
    e: Env,
    rules: Rules,
    of: Correlation,
    inner: bool,
    rows: Table,
    all: Seq<Hit>,
    out: Table,
) -> bool {
    if looks_near(of) {
        exists|found: Seq<Seq<int>>| #[trigger]
            is_near_each_other(e, rules, of, inner, rows, all, out, found)
    } else {
        exists|left: Seq<int>| #[trigger]
            are_read(once(e, of), all.len(), same_hits(e, rules, of, all), left) && is_counted_in(
                e,
                rules,
                of,
                inner,
                rows_of(rows, left),
                some_of(all, left),
                out,
            )
    }
}

/// Whether the rows of each rule are read as this.
pub open spec fn are_cut(
    e: Env,
    rules: Rules,
    of: Correlation,
    tabs: Seq<Table>,
    cuts: Seq<Cut>,
) -> bool {
    &&& cuts.len() == tabs.len()
    &&& forall|n: int| 0 <= n < tabs.len() ==> is_cut(e, rules, of, n, tabs[n], #[trigger] cuts[n])
}

/// The rows of each rule, one for each hit that they are read as.
pub open spec fn cut_rows(tabs: Seq<Table>, cuts: Seq<Cut>) -> Seq<Table> {
    Seq::new(tabs.len(), |n: int| rows_of(tabs[n], cuts[n].from))
}

/// And the hits.
pub open spec fn cut_hits(cuts: Seq<Cut>) -> Seq<Seq<Hit>> {
    Seq::new(cuts.len(), |n: int| cuts[n].parts)
}

/// Whether a table is what a correlation finds in the rows of its rules.
pub open spec fn is_found(
    e: Env,
    rules: Rules,
    of: Correlation,
    inner: bool,
    tabs: Seq<Table>,
    out: Table,
) -> bool {
    exists|cuts: Seq<Cut>| #[trigger]
        are_cut(e, rules, of, tabs, cuts) && is_found_in(
            e,
            rules,
            of,
            inner,
            cut_rows(tabs, cuts).flatten(),
            cut_hits(cuts).flatten(),
            out,
        )
}

/// Whether some tables are what some plans have, wherever they stand.
pub open spec fn are_tables(w: World, qs: Seq<means::Plan>, tabs: Seq<Table>) -> bool {
    &&& tabs.len() == qs.len()
    &&& forall|n: int| 0 <= n < qs.len() ==> has_table(w, #[trigger] qs[n], tabs[n])
}

/// Whether a plan has a table somewhere.
pub open spec fn has_table(w: World, q: means::Plan, tab: Table) -> bool {
    exists|below: Scope| #[trigger] table(w, q, below) == Ok::<Table, Stop>(tab)
}

/// Whether one of some plans stops so.
pub open spec fn one_stops(w: World, qs: Seq<means::Plan>, stop: Stop) -> bool {
    exists|n: int, below: Scope|
        0 <= n < qs.len() && #[trigger] table(w, qs[n], below) == Err::<Table, Stop>(stop)
}

/// Whether a table is what a correlation finds in the rows of its rules' plans `qs`. Where all rows
/// are of something that happened, it stops only where one of them does, and else it has what the
/// correlation finds.
pub open spec fn has_found(
    rules: Rules,
    of: Correlation,
    inner: bool,
    w: World,
    qs: Seq<means::Plan>,
    made: Fate<Table>,
) -> bool {
    ||| made matches Err(stop) && one_stops(w, qs, stop)
    ||| exists|tabs: Seq<Table>| #[trigger]
        are_tables(w, qs, tabs) && (all_happened(rules, of, tabs) ==> (made matches Ok(out)
            && is_found(w.env, rules, of, inner, tabs, out)))
}

/// Whether a plan has such a table, wherever it stands.
pub open spec fn correlates(
    rules: Rules,
    of: Correlation,
    inner: bool,
    qs: Seq<means::Plan>,
    p: means::Plan,
) -> bool {
    forall|w: World, at: Scope| has_found(rules, of, inner, w, qs, #[trigger] table(w, p, at))
}

/// Whether the definition reads some drafts as these plans.
pub open spec fn are_plans(drafts: Seq<Plan>, qs: Seq<means::Plan>) -> bool {
    &&& qs.len() == drafts.len()
    &&& forall|n: int| 0 <= n < qs.len() ==> says_plan((#[trigger] drafts[n]).formal(), qs[n])
}

/// Whether a draft is of a plan that finds what the correlation does in the rows of `inputs`.
pub open spec fn finds(
    rules: Rules,
    of: Correlation,
    inner: bool,
    inputs: Seq<Plan>,
    made: Plan,
) -> bool {
    forall|p: means::Plan| #[trigger]
        says_plan(made.formal(), p) ==> exists|qs: Seq<means::Plan>| #[trigger]
            are_plans(inputs, qs) && correlates(rules, of, inner, qs, p)
}

} // verus!
