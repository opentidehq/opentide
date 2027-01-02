//! `match()` by one field or several over a lookup file with `include=[]`: the events that a row of
//! the file has in the column, in the letter case or with `ignoreCase=true`, or, with
//! `mode=cidr`, in a subnet of which the field's address is, or, with `mode=glob` by one field,
//! by a pattern of which the field's text is.
//!
//! With `strict=false` the function "lets all events through", each once.
//!
//! With `nrows`, a number or `max`, "Each matching row will generate a separate event":
//! the plan keeps so many of the rows that meet, and the apply gives the event once for each.
//!
//! `include`: "If no argument is given, include all columns"; `column` "defaults to the
//! field parameter"; without `mode`, `ignoreCase`, `nrows` and `strict` a cell is compared
//! "using exact string matching", one row is used, and the function "selects only the
//! events that match a key in the file" (functions-match). An `include` that names no
//! column adds none. Every other form, a name that the query gives a table of its own, and
//! rows in an order of their own, are left to `join_entry`.

#[cfg(verus_keep_ghost)]
use super::super::super::keyed_test::{How, folding, mode_of};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::switch;
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
use opentide_cql::reading::Call;
use vstd::prelude::*;

use super::super::super::steps::written::{
    each_once, given, names_written, switched, text_written,
};
use super::super::super::{Flow, Lowerer};
use super::included::all_named;
use crate::form::Plan;
use crate::form::Term;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::bridge::{lemma_fit_sees, lemma_worth_there};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::lemma_projects;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{
    May, Shape, Stage, all_alike, an_order, arranged, asked, behind, event_of, events, fit, flows,
    in_turn, lemma_kept_sits, sits, text_files, worth_there,
};
#[cfg(verus_keep_ghost)]
use super::super::super::keyed_all::{keys_all, param};
#[cfg(verus_keep_ghost)]
use super::super::super::keyed_all::{lemma_all_passed, lemma_rows_met, meets_all};
#[cfg(verus_keep_ghost)]
use super::super::super::keyed_test::cell_of;
#[cfg(verus_keep_ghost)]
use super::super::super::lemma_plans_files;
#[cfg(verus_keep_ghost)]
use super::super::super::lemma_plans_vendors;
#[cfg(verus_keep_ghost)]
use super::super::super::matched::lemma_matched;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, Layout, args_of, argument, field};
#[cfg(verus_keep_ghost)]
use super::super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::super::seen::{lemma_field_seen, one_string};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::in_any_order;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::joins::{Include, Lookup, Mode, match_rows};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::joins::{file_row, match_event, match_table};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::calls::is_box;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{names_given, of_parameters, once_each, spelled};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::joins::rows_given;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::joins::{
    defined_table, file_rows, join_means, looked_up, rows_tried,
};
#[cfg(verus_keep_ghost)]
use super::super::super::unmatched::{has_meeting, lemma_nothing_set, picks};
#[cfg(verus_keep_ghost)]
use super::super::super::unmatched_said::{had, lemma_cell, lemma_matched_stage, unmatched};
#[cfg(verus_keep_ghost)]
use super::super::super::unmatched_said::{lemma_copies_counted, lemma_met_count, times_taken};
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
#[cfg(verus_keep_ghost)]
use super::included::{all_worth, keyed, keys_in, params_of};
#[cfg(verus_keep_ghost)]
use super::unmatched::{field_of, gives_filtered, lemma_as_stage, row_found};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Keys, Limit, Order, Predicate};
#[cfg(verus_keep_ghost)]
use crate::lookup::lemma_reference;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{is_node, lemma_count, lemma_keep_says, lemma_order};
#[cfg(verus_keep_ghost)]
use crate::made::says;
#[cfg(verus_keep_ghost)]
use crate::made::{each, each_pair};
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
use crate::placed;
#[cfg(verus_keep_ghost)]
use crate::told::applied::{beside, is_run_of, passed_in};
#[cfg(verus_keep_ghost)]
use crate::told::joined::{laid, lemma_apply_known};
#[cfg(verus_keep_ghost)]
use crate::told::lookup::rows_of;
#[cfg(verus_keep_ghost)]
use crate::told::plans::lemma_node;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_all, has_plans, lemma_table_of, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_keep_sorted_tells, lemma_map_tells, set_on};
#[cfg(verus_keep_ghost)]
use crate::told::{first_in, kept};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Stop, as_map, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Tuple, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::stored;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{merged, unbacked};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::over;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{KeepTies, PastKeep};

verus! {

/// The nodes of the lookup: an inner `apply` of the input's rows, whose plan takes a row of
/// the file that the condition takes.
pub open spec fn looks_in(
    p: means::Plan,
    input: formal::Json,
    w: World,
    cond: crate::form::Predicate,
    file: Text,
    keys: Seq<Term>,
    strict: bool,
) -> bool {
    p matches means::Plan::Apply { input: read, params, plan, left, max, .. } && {
        &&& says_plan(input, *read)
        &&& left == !strict
        &&& max is None
        &&& params_of(params, keys)
        &&& picks(w, *plan, cond, file, Seq::<(Text, Value)>::empty())
    }
}

/// Whether the lookup keeps an event: some row of the file meets its field, or `strict` is
/// false.
pub open spec fn met_in(
    h: How,
    file: Text,
    columns: Seq<Text>,
    fields: Seq<Text>,
    strict: bool,
) -> spec_fn(Ground, super::super::super::stages::Event) -> bool {
    |g: Ground, e: super::super::super::stages::Event|
        !strict || !unmatched(
            h.mode,
            folding(h, g.env),
            (g.env.references)(file),
            columns,
            fields,
            e,
        )
}

/// The lookup that adds nothing.
pub open spec fn filtering(
    h: How,
    fields: Seq<Text>,
    columns: Seq<Text>,
    none: Seq<Text>,
    strict: bool,
) -> Lookup {
    Lookup {
        fields: fields,
        columns: columns,
        mode: h.mode,
        ignore_case: h.ignore,
        include: Include::Only(none),
        nrows: match_rows(),
        strict: strict,
    }
}

/// Each event as often as its number says, and none for nought.
pub open spec fn copied(
    times: spec_fn(Ground, super::super::super::stages::Event) -> nat,
) -> Stage {
    |
        g: Ground,
        before: super::super::super::stages::Events,
        after: super::super::super::stages::Events,
    |
        super::super::super::stages::joins::each_makes(
            before,
            |e: super::super::super::stages::Event, made: super::super::super::stages::Events|
                made =~= Seq::new(times(g, e), |k: int| e),
            after,
        )
}

/// What holds of a row in each part holds of the rows of the parts one after another, and
/// what each row of a part says is what the part says, as often.
proof fn lemma_parts(
    parts: Seq<Table>,
    rows: Table,
    holds: spec_fn(Record) -> bool,
    of: spec_fn(Record) -> super::super::super::stages::Event,
    made: Seq<super::super::super::stages::Events>,
)
    requires
        parts.len() == rows.len(),
        made.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> holds(#[trigger] rows[i].row),
        forall|i: int, k: int|
            0 <= i < parts.len() && 0 <= k < parts[i].len() ==> (#[trigger] parts[i][k]).row
                == rows[i].row,
        forall|i: int|
            0 <= i < rows.len() ==> #[trigger] made[i] =~= Seq::new(
                parts[i].len(),
                |k: int| of(rows[i].row),
            ),
    ensures
        forall|j: int|
            0 <= j < parts.flatten().len() ==> holds((#[trigger] parts.flatten()[j]).row),
        made.flatten() =~= parts.flatten().map_values(|t: Tuple| of(t.row)),
    decreases parts.len(),
{
    if parts.len() > 0 {
        let rest = parts.drop_first();
        let more = rows.drop_first();
        let others = made.drop_first();
        assert forall|i: int| 0 <= i < more.len() implies holds(#[trigger] more[i].row) by {
            assert(more[i] == rows[i + 1]);
        }
        assert forall|i: int, k: int| 0 <= i < rest.len() && 0 <= k < rest[i].len() implies (
        #[trigger] rest[i][k]).row == more[i].row by {
            assert(rest[i] == parts[i + 1]);
            assert(parts[i + 1][k].row == rows[i + 1].row);
        }
        assert forall|i: int| 0 <= i < more.len() implies #[trigger] others[i] =~= Seq::new(
            rest[i].len(),
            |k: int| of(more[i].row),
        ) by {
            assert(others[i] == made[i + 1]);
        }
        lemma_parts(rest, more, holds, of, others);
        let first = parts[0];
        assert(parts.flatten() == first + rest.flatten());
        assert(made.flatten() == made[0] + others.flatten());
        assert forall|j: int| 0 <= j < parts.flatten().len() implies holds(
            (#[trigger] parts.flatten()[j]).row,
        ) by {
            if j < first.len() {
                assert(parts.flatten()[j] == parts[0][j]);
                assert(holds(rows[0].row));
            } else {
                assert(parts.flatten()[j] == rest.flatten()[j - first.len()]);
            }
        }
        assert(made[0] =~= first.map_values(|t: Tuple| of(t.row))) by {
            assert forall|k: int| 0 <= k < first.len() implies #[trigger] made[0][k] == of(
                first[k].row,
            ) by {
                assert(parts[0][k].row == rows[0].row);
            }
        }
    }
}

/// The rows of a table that has each row of a flow as often as a number says are a flow of
/// its copies, where any order will do.
proof fn lemma_copies_sit(
    g: Ground,
    s: Shape,
    may: May,
    rows: Table,
    parts: Seq<Table>,
    times: spec_fn(Ground, super::super::super::stages::Event) -> nat,
)
    requires
        sits(g, s, may, rows),
        forall|g: Ground, a: Record, b: Record| #[trigger] (s.by)(g, a, b),
        parts.len() == rows.len(),
        forall|i: int, k: int|
            0 <= i < parts.len() && 0 <= k < parts[i].len() ==> (#[trigger] parts[i][k]).row
                == rows[i].row,
        forall|i: int|
            0 <= i < rows.len() ==> (#[trigger] parts[i]).len() == times(
                g,
                event_of(g, s.query, s.cols, rows[i].row),
            ),
    ensures
        sits(g, s, behind(may, copied(times)), parts.flatten()),
{
    let out = parts.flatten();
    let of = |row: Record| event_of(g, s.query, s.cols, row);
    let holds = |row: Record| fit(g, s, row);
    let made = Seq::new(rows.len(), |i: int| Seq::new(parts[i].len(), |k: int| of(rows[i].row)));
    assert forall|i: int| 0 <= i < rows.len() implies holds(#[trigger] rows[i].row) by {
        assert(fit(g, s, rows[i].row));
    }
    lemma_parts(parts, rows, holds, of, made);
    assert forall|i: int| 0 <= i < out.len() implies fit(g, s, (#[trigger] out[i]).row) by {
        assert(holds(out[i].row));
    }
    let straight = Seq::new(out.len(), |i: int| i);
    assert(is_order(straight, out.len()));
    assert(in_turn(g, s.by, out, straight));
    let first = Seq::new(rows.len(), |i: int| i);
    assert(is_order(first, rows.len()));
    assert(in_turn(g, s.by, rows, first));
    let before = arranged(events(g, s, rows), first);
    assert(may(g, before));
    assert(before =~= events(g, s, rows));
    assert(made.flatten() =~= events(g, s, out));
    assert forall|order: Seq<int>| #[trigger] in_turn(g, s.by, out, order) implies behind(
        may,
        copied(times),
    )(g, arranged(events(g, s, out), order)) by {
        let after = arranged(events(g, s, out), order);
        let makes = |
            e: super::super::super::stages::Event,
            made: super::super::super::stages::Events,
        |
            made =~= Seq::new(times(g, e), |k: int| e);
        assert forall|i: int| 0 <= i < before.len() implies makes(
            before[i],
            #[trigger] made[i],
        ) by {
            assert(before[i] == of(rows[i].row));
            assert(parts[i].len() == times(g, of(rows[i].row)));
        }
        assert(is_order(order, made.flatten().len()));
        assert(in_any_order(made.flatten(), after));
        assert(super::super::super::stages::joins::each_makes(before, makes, after));
        assert(copied(times)(g, before, after));
        assert(all_alike(after, after)) by {
            assert forall|i: int| 0 <= i < after.len() implies crate::cql::flow::alike(
                #[trigger] after[i],
                after[i],
            ) by {}
        }
    }
}

/// The plan that gives the empty row for each of the first `n` rows of the reference
/// `file` that the test takes.
pub open spec fn picks_many(
    w: World,
    p: means::Plan,
    cond: crate::form::Predicate,
    file: Text,
    n: nat,
) -> bool {
    p matches means::Plan::Map { input, set, keep, drop } && {
        &&& set.len() == 0
        &&& keep matches Some(names) && names.names.len() == 0 && names.like.len() == 0
        &&& drop.names.len() == 0 && drop.like.len() == 0
        &&& *input matches means::Plan::Keep { input, n: most, per, order, ties, past } && {
            &&& per.terms.len() == 0
            &&& order is Set && order->Set_0.len() == 0
            &&& ties == means::Choice::Set(KeepTies::Pick)
            &&& past == means::Choice::Set(PastKeep::Cut)
            &&& taken(w.env, most) == n
            &&& *input matches means::Plan::Filter { input, condition } && {
                &&& says(cond.formal(), condition)
                &&& *input matches means::Plan::Reference { name, .. } && name == file
            }
        }
    }
}

/// The smaller of the rows that meet and the rows that are kept.
pub open spec fn at_most(count: nat, n: nat) -> nat {
    if count < n {
        count
    } else {
        n
    }
}

/// How many rows of the file meet the values.
pub open spec fn meeting(w: World, h: How, file: Text, columns: Seq<Text>, vs: Seq<Value>) -> nat {
    kept(
        unbacked(rows_of(w, file)),
        |row: Record| meets_all(h.mode, folding(h, w.env), vs, columns, row),
    ).len()
}

/// An empty row, as often as said.
pub open spec fn empties(count: nat) -> Table {
    Seq::new(count, |i: int| Tuple { row: Seq::<(Text, Value)>::empty(), behind: Set::empty() })
}

/// What such a plan gives where `vs` is passed in.
#[verifier::spinoff_prover]
proof fn lemma_picked_many(
    h: How,
    w: World,
    p: means::Plan,
    at: Scope,
    cond: crate::form::Predicate,
    columns: Seq<Text>,
    file: Text,
    vs: Seq<Value>,
    n: nat,
)
    requires
        keys_all(h, cond, columns),
        picks_many(w, p, cond, file, n),
        vs.len() == columns.len(),
        forall|k: int|
            0 <= k < columns.len() ==> at.params.contains_pair(param(k), #[trigger] vs[k])
                && one_string(vs[k]),
        forall|i: int, k: int|
            0 <= i < rows_of(w, file).len() && 0 <= k < columns.len() ==> one_string(
                cell_of(#[trigger] rows_of(w, file)[i], #[trigger] columns[k]),
            ),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(empties(at_most(meeting(w, h, file, columns, vs), n))),
{
    let keep = *p->Map_input;
    let filtered = *keep->Keep_input;
    let all = rows_of(w, file);
    let holds = |row: Record| meets_all(h.mode, folding(h, w.env), vs, columns, row);
    let place = at.part(0).part(0);
    assert forall|k: int| 0 <= k < columns.len() implies place.params.contains_pair(
        param(k),
        #[trigger] vs[k],
    ) && one_string(vs[k]) by {
        assert(at.params.contains_pair(param(k), vs[k]));
    }
    lemma_rows_met(h, w, filtered, place, cond, columns, file, vs);
    let taken_rows = kept(unbacked(all), holds);

    let nothing = |row: Record| Seq::<Value>::empty();
    lemma_keep_sorted_tells(w, keep, at.part(0), nothing);
    let first = table(w, keep, at.part(0))->Ok_0;
    assert(first.len() == at_most(taken_rows.len(), n));

    let set = p->Map_set;
    let values = |row: Record| Seq::<Value>::empty();
    lemma_map_tells(w, p, at, values);
    let drop = p->Map_drop;
    let stays = p->Map_keep;
    let none = Seq::<(Text, Value)>::empty();
    assert forall|t: Tuple| #[trigger] set_on(t.row, set, stays, drop, values(t.row)) == none by {
        lemma_nothing_set(t.row, set, stays, drop, values(t.row));
    }
    let made = table(w, p, at)->Ok_0;
    assert(made.len() == first.len());
    assert forall|j: int| 0 <= j < made.len() implies made[j] == #[trigger] empties(
        at_most(taken_rows.len(), n),
    )[j] by {
        // The rows kept are the reference's, which have no events behind them.
        let found = choose|found: Seq<int>| #[trigger]
            is_order(found, taken_rows.len()) && first == first_in(taken_rows, found, n);
        let one = taken_rows[found[j]];
        assert(0 <= found[j] < taken_rows.len());
        assert(first[j] == one);
        assert(taken_rows.contains(one));
        unbacked(all).lemma_filter_contains_rev(|t: Tuple| holds(t.row), one);
        assert(one.behind == Set::<Seq<char>>::empty());
    }
    assert(made =~= empties(at_most(taken_rows.len(), n)));
}

/// How often the apply gives a row of the input that so many rows of the file meet.
pub open spec fn times_of(count: nat, n: nat, every: bool) -> nat {
    if at_most(count, n) == 0 && every {
        1
    } else {
        at_most(count, n)
    }
}

/// What one row of the input gives behind the apply: itself, as often as its run gives
/// the empty row, and once where the apply keeps a row with none.
proof fn lemma_one_copied(one: Tuple, count: nat, n: nat, every: bool)
    ensures
        laid(one, empties(at_most(count, n)), every) =~= Seq::new(
            times_of(count, n, every),
            |j: int| one,
        ),
{
    let none = Seq::<(Text, Value)>::empty();
    let found = empties(at_most(count, n));
    if !(found.len() == 0 && every) {
        let made = beside(one, found);
        assert forall|j: int| 0 <= j < made.len() implies #[trigger] made[j] == one by {
            broadcast use vstd::seq_lib::group_filter_ensures;

            reveal_with_fuel(Seq::filter, 2);
            reveal_with_fuel(over, 2);
            let wins = |c: (Text, Value)|
                !(opentide_semantics::value::value_at(none, c.0) is Missing)
                    || !opentide_semantics::value::holds(one.row, c.0);
            assert(none.filter(wins) =~= none);
            assert(found[j].row == none);
            assert(merged(one.row, none) =~= one.row);
            assert(one.behind.union(Set::empty()) =~= one.behind);
        }
    }
}

/// The apply gives each row of the input as often as rows of the file meet its key, `n`
/// at most, and once where none does and `strict` is false.
#[verifier::spinoff_prover]
proof fn lemma_applied_copies(
    h: How,
    w: World,
    p: means::Plan,
    at: Scope,
    cond: crate::form::Predicate,
    columns: Seq<Text>,
    file: Text,
    key: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
    every: bool,
    n: nat,
)
    requires
        forall|row: Record| #[trigger]
            good(row) ==> key(row).len() == columns.len() && (forall|k: int|
                0 <= k < columns.len() ==> one_string(#[trigger] key(row)[k])),
        p matches means::Plan::Apply { input: read, params, plan, left, max, .. } && {
            &&& left == every
            &&& max is None
            &&& params.len() == columns.len()
            &&& forall|i: int| 0 <= i < params.len() ==> (#[trigger] params[i]).0 == param(i)
            &&& keys_all(h, cond, columns)
            &&& picks_many(w, *plan, cond, file, n)
            &&& forall|here: Scope| #[trigger]
                within(here, at) && good(here.row) ==> forall|i: int|
                    0 <= i < params.len() ==> #[trigger] gives(
                        w,
                        params[i].1,
                        here,
                        key(here.row)[i],
                    )
            &&& table(w, *read, at.part(0)) matches Ok(rows) ==> forall|i: int|
                0 <= i < rows.len() ==> good((#[trigger] rows[i]).row)
        },
        forall|i: int, k: int|
            0 <= i < rows_of(w, file).len() && 0 <= k < columns.len() ==> one_string(
                cell_of(#[trigger] rows_of(w, file)[i], #[trigger] columns[k]),
            ),
    ensures
        p matches means::Plan::Apply { input: read, .. } && table(w, p, at) == match table(
            w,
            *read,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(
                Seq::new(
                    rows.len(),
                    |i: int|
                        Seq::new(
                            times_of(meeting(w, h, file, columns, key(rows[i].row)), n, every),
                            |j: int| rows[i],
                        ),
                ).flatten(),
            ),
        },
{
    let read = *p->Apply_input;
    let params = p->Apply_params;
    let plan = *p->Apply_plan;
    let values = |row: Record| Seq::new(params.len(), |k: int| key(row)[k]);
    let inner = |given: Record|
        empties(
            at_most(
                meeting(
                    w,
                    h,
                    file,
                    columns,
                    Seq::new(columns.len(), |k: int| as_map(given)[param(k)]),
                ),
                n,
            ),
        );
    assert forall|here: Scope, k: int|
        within(here, at) && good(here.row) && 0 <= k < params.len() implies #[trigger] gives(
        w,
        params[k].1,
        here,
        values(here.row)[k],
    ) by {
        assert(gives(w, params[k].1, here, key(here.row)[k]));
    }
    assert forall|here: Scope, row: Record|
        good(row) && #[trigger] is_run_of(here, at, passed_in(params, values(row))) implies table(
        w,
        plan,
        here,
    ) == Ok::<Table, Stop>(inner(passed_in(params, values(row)))) by {
        let v = values(row);
        assert(v =~= key(row));
        lemma_all_passed(params, v);
        let given = passed_in(params, v);
        assert(Seq::new(columns.len(), |k: int| as_map(given)[param(k)]) =~= v);
        assert forall|k: int| 0 <= k < columns.len() implies here.params.contains_pair(
            param(k),
            #[trigger] v[k],
        ) && one_string(v[k]) by {
            assert(as_map(given).contains_pair(param(k), v[k]));
        }
        lemma_picked_many(h, w, plan, here, cond, columns, file, v, n);
    }
    lemma_apply_known(w, p, at, values, good, inner);
    if let Ok(rows) = table(w, read, at.part(0)) {
        let want = Seq::new(
            rows.len(),
            |i: int|
                Seq::new(
                    times_of(meeting(w, h, file, columns, key(rows[i].row)), n, every),
                    |j: int| rows[i],
                ),
        );
        let got = Seq::new(
            rows.len(),
            |i: int| laid(rows[i], inner(passed_in(params, values(rows[i].row))), every),
        );
        assert forall|i: int| 0 <= i < rows.len() implies got[i] == #[trigger] want[i] by {
            let v = values(rows[i].row);
            assert(v =~= key(rows[i].row));
            lemma_all_passed(params, v);
            let given = passed_in(params, v);
            assert(Seq::new(columns.len(), |k: int| as_map(given)[param(k)]) =~= v);
            lemma_one_copied(rows[i], meeting(w, h, file, columns, v), n, every);
        }
        assert(got =~= want);
    }
}

/// The lookup that adds nothing, of `n` rows.
pub open spec fn copying(
    h: How,
    fields: Seq<Text>,
    columns: Seq<Text>,
    none: Seq<Text>,
    strict: bool,
    n: nat,
) -> Lookup {
    Lookup { nrows: n, ..filtering(h, fields, columns, none, strict) }
}

/// How often the pages give an event of this lookup.
pub open spec fn times_said(
    h: How,
    file: Text,
    fields: Seq<Text>,
    columns: Seq<Text>,
    strict: bool,
    n: nat,
) -> spec_fn(Ground, super::super::super::stages::Event) -> nat {
    |g: Ground, e: super::super::super::stages::Event|
        times_taken(
            rows_asked(g),
            (g.env.references)(file).map_values(|r: Record| file_row(r)),
            copying(h, fields, columns, Seq::empty(), strict, n),
            e,
        )
}

/// The copies are what the pages say of the lookup.
#[verifier::spinoff_prover]
proof fn lemma_copied_stage(
    h: How,
    g: Ground,
    before: super::super::super::stages::Events,
    after: super::super::super::stages::Events,
    file: Text,
    fields: Seq<Text>,
    columns: Seq<Text>,
    none: Seq<Text>,
    strict: bool,
    n: nat,
)
    requires
        none.len() == 0,
        n > 0,
        copied(times_said(h, file, fields, columns, strict, n))(g, before, after),
    ensures
        looked_up(
            file_rows(file),
            copying(h, fields, columns, none, strict, n),
            false,
            "_now"@,
            false,
        )(g, before, after),
{
    let times = times_said(h, file, fields, columns, strict, n);
    let t = copying(h, fields, columns, none, strict, n);
    assert(none =~= Seq::<Text>::empty());
    let q = rows_asked(g);
    let rows = (g.env.references)(file).map_values(|r: Record| file_row(r));
    let copies = |e: super::super::super::stages::Event, made: super::super::super::stages::Events|
        made =~= Seq::new(times(g, e), |k: int| e);
    let said = |e: super::super::super::stages::Event, made: super::super::super::stages::Events|
        match_event(q, rows, t, e, made);
    assert(super::super::super::stages::joins::each_makes(before, copies, after));
    let made = choose|made: Seq<super::super::super::stages::Events>|
        #![trigger made.flatten()]
        made.len() == before.len() && (forall|i: int|
            0 <= i < before.len() ==> copies(before[i], #[trigger] made[i])) && in_any_order(
            made.flatten(),
            after,
        );
    assert forall|i: int| 0 <= i < before.len() implies said(before[i], #[trigger] made[i]) by {
        let e = before[i];
        assert(copies(e, made[i]));
        assert(made[i] =~= Seq::new(times(g, e), |k: int| e));
        lemma_copies_counted(q, rows, t, e);
    }
    assert(super::super::super::stages::joins::each_makes(before, said, after));
    assert(match_table(q, before, rows, t, after));
    assert(file_rows(file)(g, rows));
}

/// The `apply` gives the events as often as the pages say.
#[verifier::spinoff_prover]
proof fn lemma_copied_flows(
    h: How,
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    cond: crate::form::Predicate,
    file: Text,
    columns: Seq<Text>,
    fields: Seq<Text>,
    keys: Seq<Term>,
    strict: bool,
    n: nat,
)
    requires
        flows(input, names, s, may),
        forall|g: Ground, a: Record, b: Record| #[trigger] (s.by)(g, a, b),
        n > 0,
        forall|g: Ground| #[trigger]
            (names.given)(g) ==> super::super::super::flow::vendors(g) && text_files(g),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(j, p) && #[trigger] has_plans(w, names) ==> looks_many(
                p,
                input,
                w,
                cond,
                file,
                keys,
                strict,
                n,
            ),
        keys_all(h, cond, columns),
        keyed(fields, columns),
        all_worth(names, s.query, s.cols, keys, fields),
    ensures
        flows(j, names, s, behind(may, copied(times_said(h, file, fields, columns, strict, n)))),
{
    let times = times_said(h, file, fields, columns, strict, n);
    let last = |g: Ground, rows: Table| sits(g, s, behind(may, copied(times)), rows);
    let first = |g: Ground, rows: Table| sits(g, s, may, rows);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && last(ground(w), rows)) by {
        let g = ground(w);
        assert((names.given)(g));
        assert(looks_many(p, input, w, cond, file, keys, strict, n));
        let read = *p->Apply_input;
        let params = p->Apply_params;
        lemma_table_of(w, input, read, at.part(0), names, first);
        let rows = table(w, read, at.part(0))->Ok_0;
        let of = |row: Record| keys_in(g, s.query, s.cols, fields, row);
        let good = |row: Record| fit(g, s, row);
        assert forall|row: Record| #[trigger] good(row) implies of(row).len() == columns.len() && (
        forall|k: int| 0 <= k < columns.len() ==> one_string(#[trigger] of(row)[k])) by {
            let here = Scope { row, ..at };
            lemma_fit_sees(w, names, s, row, here);
            assert forall|k: int| 0 <= k < columns.len() implies one_string(
                #[trigger] of(row)[k],
            ) by {
                assert(fields[k].len() > 0);
                lemma_field_seen(
                    super::super::super::seen::Place { query: s.query, cols: s.cols },
                    asked(g, s.query, s.cols, row),
                    w,
                    here,
                    fields[k],
                );
            }
        }
        assert forall|here: Scope| #[trigger] within(here, at) && good(here.row) implies forall|
            i: int,
        |
            0 <= i < params.len() ==> #[trigger] gives(w, params[i].1, here, of(here.row)[i]) by {
            assert(super::super::super::flow::sound(g, s.query, s.cols, here.row));
            assert forall|i: int| 0 <= i < params.len() implies #[trigger] gives(
                w,
                params[i].1,
                here,
                of(here.row)[i],
            ) by {
                assert(worth_there(names, s.query, s.cols, keys[i], field_of(fields[i])));
                let says = field_of(fields[i]);
                assert(worth(w, keys[i], here, says(asked(g, s.query, s.cols, here.row))));
                assert(says_term(keys[i].formal(), params[i].1));
            }
        }
        let file_of = rows_of(w, file);
        assert forall|i: int, k: int|
            0 <= i < file_of.len() && 0 <= k < columns.len() implies one_string(
            cell_of(#[trigger] file_of[i], #[trigger] columns[k]),
        ) by {
            let held = (g.env.references)(file)[i];
            assert(file_of[i] == stored(held));
            assert forall|m: Text| one_string(#[trigger] value_at(stored(held), m)) by {
                reveal(super::super::super::flow::text_files);
                assert(super::super::super::flow::a_text(value_at(stored(held), m)));
            }
            lemma_cell(held, columns[k]);
        }
        assert forall|i: int| 0 <= i < rows.len() implies good((#[trigger] rows[i]).row) by {
            assert(fit(g, s, rows[i].row));
        }
        lemma_applied_copies(h, w, p, at, cond, columns, file, of, good, !strict, n);
        let parts = Seq::new(
            rows.len(),
            |i: int|
                Seq::new(
                    times_of(meeting(w, h, file, columns, of(rows[i].row)), n, !strict),
                    |k: int| rows[i],
                ),
        );
        assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] parts[i]).len() == times(
            g,
            event_of(g, s.query, s.cols, rows[i].row),
        ) by {
            let row = rows[i].row;
            let e = event_of(g, s.query, s.cols, row);
            let t = copying(h, fields, columns, Seq::empty(), strict, n);
            assert(had(fields, e) =~= of(row));
            assert forall|i: int, m: Text|
                0 <= i < (g.env.references)(file).len() implies one_string(
                #[trigger] value_at(stored(#[trigger] (g.env.references)(file)[i]), m),
            ) by {
                reveal(super::super::super::flow::text_files);
                assert(super::super::super::flow::a_text(
                    value_at(stored((g.env.references)(file)[i]), m),
                ));
            }
            lemma_met_count(h, g, file, t, fields, columns, e);
            let held = (g.env.references)(file).map_values(|r: Record| stored(r));
            assert(file_of =~= held);
            lemma_count_unbacked(
                held,
                |r: Record| meets_all(h.mode, folding(h, g.env), had(fields, e), columns, r),
            );
            assert(folding(h, w.env) == folding(h, g.env));
        }
        lemma_copies_sit(g, s, may, rows, parts, times);
    }
    reveal(table_of);
}

/// A filter of rows with nothing behind them keeps as many as the filter of the records.
proof fn lemma_count_unbacked(of: Seq<Record>, holds: spec_fn(Record) -> bool)
    ensures
        kept(unbacked(of), holds).len() == of.filter(holds).len(),
    decreases of.len(),
{
    reveal_with_fuel(Seq::filter, 2);
    if of.len() == 0 {
        assert(unbacked(of) =~= Seq::<Tuple>::empty());
    } else {
        let rest = of.drop_last();
        lemma_count_unbacked(rest, holds);
        assert(unbacked(of).drop_last() =~= unbacked(rest));
        assert(unbacked(of).last().row == of.last());
    }
}

/// The nodes of the step give the events as often as the pages say.
#[verifier::spinoff_prover]
proof fn lemma_copied_lookup(
    h: How,
    last: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    cond: crate::form::Predicate,
    file: Text,
    columns: Seq<Text>,
    fields: Seq<Text>,
    none: Seq<Text>,
    keys: Seq<Term>,
    strict: bool,
    n: nat,
)
    requires
        flows(input, names, s, may),
        s.by == super::super::super::flow::ways::by_keys(Seq::empty(), false),
        n > 0,
        none.len() == 0,
        forall|g: Ground| #[trigger]
            (names.given)(g) ==> super::super::super::flow::vendors(g) && text_files(g),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(last, p) && #[trigger] has_plans(w, names) ==> looks_many(
                p,
                input,
                w,
                cond,
                file,
                keys,
                strict,
                n,
            ),
        keys_all(h, cond, columns),
        keyed(fields, columns),
        all_worth(names, s.query, s.cols, keys, fields),
    ensures
        flows(
            last,
            names,
            s,
            behind(
                may,
                looked_up(
                    file_rows(file),
                    copying(h, fields, columns, none, strict, n),
                    false,
                    "_now"@,
                    false,
                ),
            ),
        ),
{
    let stage = looked_up(
        file_rows(file),
        copying(h, fields, columns, none, strict, n),
        false,
        "_now"@,
        false,
    );
    let times = times_said(h, file, fields, columns, strict, n);
    assert(forall|g: Ground, a: Record, b: Record| #[trigger] (s.by)(g, a, b));
    lemma_copied_flows(h, last, input, names, s, may, cond, file, columns, fields, keys, strict, n);
    assert forall|g: Ground, before, after| #[trigger]
        copied(times)(g, before, after) implies stage(g, before, after) by {
        lemma_copied_stage(h, g, before, after, file, fields, columns, none, strict, n);
    }
    lemma_wider(last, names, s, may, copied(times), stage);
}

/// A flow behind a stage is one behind every stage that allows as much.
proof fn lemma_wider(j: formal::Json, names: Names, s: Shape, may: May, one: Stage, other: Stage)
    requires
        flows(j, names, s, behind(may, one)),
        forall|g: Ground, before, after| #[trigger]
            one(g, before, after) ==> other(g, before, after),
    ensures
        flows(j, names, s, behind(may, other)),
{
    assert forall|g: Ground, events| #[trigger] behind(may, one)(g, events) implies behind(
        may,
        other,
    )(g, events) by {
        let (before, made) = choose|before, made| #[trigger]
            may(g, before) && #[trigger] one(g, before, made)
                && super::super::super::flow::all_alike(made, events);
        assert(other(g, before, made));
    }
    assert forall|g: Ground, rows: Table|
        sits(g, s, behind(may, one), rows) implies #[trigger] sits(
        g,
        s,
        behind(may, other),
        rows,
    ) by {
        assert forall|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order) implies behind(
            may,
            other,
        )(g, arranged(events(g, s, rows), order)) by {
            assert(behind(may, one)(g, arranged(events(g, s, rows), order)));
        }
    }
    reveal(table_of);
}

/// The nodes of the lookup of `n` rows.
pub open spec fn looks_many(
    p: means::Plan,
    input: formal::Json,
    w: World,
    cond: crate::form::Predicate,
    file: Text,
    keys: Seq<Term>,
    strict: bool,
    n: nat,
) -> bool {
    p matches means::Plan::Apply { input: read, params, plan, left, max, .. } && {
        &&& says_plan(input, *read)
        &&& left == !strict
        &&& max is None
        &&& params_of(params, keys)
        &&& picks_many(w, *plan, cond, file, n)
    }
}

/// An `apply` of the input, whose plan takes the first rows, looks them up.
proof fn lemma_look_many(
    last: formal::Json,
    input: formal::Json,
    taken: formal::Json,
    names: Names,
    cond: crate::form::Predicate,
    file: Text,
    keys: Seq<Term>,
    strict: bool,
    n: nat,
)
    requires
        forall|p: means::Plan| #[trigger]
            says_plan(last, p) ==> (p matches means::Plan::Apply {
                input: read,
                params,
                plan,
                left,
                max,
                ..
            } && {
                &&& says_plan(input, *read)
                &&& left == !strict
                &&& max is None
                &&& params_of(params, keys)
                &&& says_plan(taken, *plan)
            }),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(taken, p) ==> #[trigger] picks_many(w, p, cond, file, n),
    ensures
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(last, p) && #[trigger] has_plans(w, names) ==> looks_many(
                p,
                input,
                w,
                cond,
                file,
                keys,
                strict,
                n,
            ),
{
    assert forall|w: World, p: means::Plan| #[trigger]
        says_plan(last, p) && #[trigger] has_plans(w, names) implies looks_many(
        p,
        input,
        w,
        cond,
        file,
        keys,
        strict,
        n,
    ) by {
        let plan = *p->Apply_plan;
        assert(says_plan(taken, plan));
        assert(picks_many(w, plan, cond, file, n));
    }
}

/// The `apply` keeps the events that a row of the file meets.
#[verifier::spinoff_prover]
proof fn lemma_matched_flows(
    h: How,
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    stage: Stage,
    cond: crate::form::Predicate,
    file: Text,
    columns: Seq<Text>,
    fields: Seq<Text>,
    keys: Seq<Term>,
    strict: bool,
)
    requires
        flows(input, names, s, may),
        an_order(s.by),
        forall|g: Ground| #[trigger]
            (names.given)(g) ==> super::super::super::flow::vendors(g) && text_files(g),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(j, p) && #[trigger] has_plans(w, names) ==> looks_in(
                p,
                input,
                w,
                cond,
                file,
                keys,
                strict,
            ),
        keys_all(h, cond, columns),
        keyed(fields, columns),
        all_worth(names, s.query, s.cols, keys, fields),
        forall|g: Ground, before: super::super::super::stages::Events|
            (names.given)(g) ==> #[trigger] gives_filtered(
                stage,
                g,
                before,
                met_in(h, file, columns, fields, strict),
            ),
    ensures
        flows(j, names, s, behind(may, stage)),
{
    let last = |g: Ground, rows: Table| sits(g, s, behind(may, stage), rows);
    let first = |g: Ground, rows: Table| sits(g, s, may, rows);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && last(ground(w), rows)) by {
        let g = ground(w);
        assert((names.given)(g));
        assert(looks_in(p, input, w, cond, file, keys, strict));
        let read = *p->Apply_input;
        let params = p->Apply_params;
        lemma_table_of(w, input, read, at.part(0), names, first);
        let rows = table(w, read, at.part(0))->Ok_0;
        let of = |row: Record| keys_in(g, s.query, s.cols, fields, row);
        let good = |row: Record| fit(g, s, row);
        assert forall|row: Record| #[trigger] good(row) implies of(row).len() == columns.len() && (
        forall|k: int| 0 <= k < columns.len() ==> one_string(#[trigger] of(row)[k])) by {
            let here = Scope { row, ..at };
            lemma_fit_sees(w, names, s, row, here);
            assert forall|k: int| 0 <= k < columns.len() implies one_string(
                #[trigger] of(row)[k],
            ) by {
                assert(fields[k].len() > 0);
                lemma_field_seen(
                    super::super::super::seen::Place { query: s.query, cols: s.cols },
                    asked(g, s.query, s.cols, row),
                    w,
                    here,
                    fields[k],
                );
            }
        }
        assert forall|here: Scope| #[trigger] within(here, at) && good(here.row) implies forall|
            i: int,
        |
            0 <= i < params.len() ==> #[trigger] gives(w, params[i].1, here, of(here.row)[i]) by {
            assert(super::super::super::flow::sound(g, s.query, s.cols, here.row));
            assert forall|i: int| 0 <= i < params.len() implies #[trigger] gives(
                w,
                params[i].1,
                here,
                of(here.row)[i],
            ) by {
                assert(worth_there(names, s.query, s.cols, keys[i], field_of(fields[i])));
                let says = field_of(fields[i]);
                assert(worth(w, keys[i], here, says(asked(g, s.query, s.cols, here.row))));
                assert(says_term(keys[i].formal(), params[i].1));
            }
        }
        let file_of = rows_of(w, file);
        assert forall|i: int, k: int|
            0 <= i < file_of.len() && 0 <= k < columns.len() implies one_string(
            cell_of(#[trigger] file_of[i], #[trigger] columns[k]),
        ) by {
            let held = (g.env.references)(file)[i];
            assert(file_of[i] == stored(held));
            assert forall|n: Text| one_string(#[trigger] value_at(stored(held), n)) by {
                reveal(super::super::super::flow::text_files);
                assert(super::super::super::flow::a_text(value_at(stored(held), n)));
            }
            lemma_cell(held, columns[k]);
        }
        assert forall|i: int| 0 <= i < rows.len() implies good((#[trigger] rows[i]).row) by {
            assert(fit(g, s, rows[i].row));
        }
        lemma_matched(h, w, p, at, cond, columns, file, of, good, !strict);
        let holds = met_in(h, file, columns, fields, strict);
        assert forall|before: super::super::super::stages::Events| #[trigger]
            gives_filtered(stage, g, before, holds) by {
            assert(gives_filtered(stage, g, before, met_in(h, file, columns, fields, strict)));
        }
        let passes = |row: Record| holds(g, event_of(g, s.query, s.cols, row));
        let other = |row: Record|
            !strict || has_meeting(h.mode, folding(h, w.env), file_of, columns, of(row));
        assert(file_of =~= (g.env.references)(file).map_values(|row: Record| stored(row)));
        assert forall|row: Record| #[trigger] passes(row) == other(row) by {
            assert(had(fields, event_of(g, s.query, s.cols, row)) =~= of(row));
        }
        assert(passes =~= other);
        lemma_kept_sits(g, s, may, rows, holds);
        let out = crate::told::kept(rows, passes);
        lemma_as_stage(g, s, s, may, out, holds, stage);
    }
    reveal(table_of);
}

/// An `apply` of the input, whose plan takes a row, looks the rows up.
proof fn lemma_look_in(
    last: formal::Json,
    input: formal::Json,
    taken: formal::Json,
    names: Names,
    cond: crate::form::Predicate,
    file: Text,
    keys: Seq<Term>,
    strict: bool,
)
    requires
        forall|p: means::Plan| #[trigger]
            says_plan(last, p) ==> (p matches means::Plan::Apply {
                input: read,
                params,
                plan,
                left,
                max,
                ..
            } && {
                &&& says_plan(input, *read)
                &&& left == !strict
                &&& max is None
                &&& params_of(params, keys)
                &&& says_plan(taken, *plan)
            }),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(taken, p) ==> #[trigger] picks(w, p, cond, file, row_found(false)),
    ensures
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(last, p) && #[trigger] has_plans(w, names) ==> looks_in(
                p,
                input,
                w,
                cond,
                file,
                keys,
                strict,
            ),
{
    assert forall|w: World, p: means::Plan| #[trigger]
        says_plan(last, p) && #[trigger] has_plans(w, names) implies looks_in(
        p,
        input,
        w,
        cond,
        file,
        keys,
        strict,
    ) by {
        let plan = *p->Apply_plan;
        assert(says_plan(taken, plan));
        assert(picks(w, plan, cond, file, row_found(false)));
    }
}

/// What `kept_keys` says of the `apply`, said of the keys.
proof fn lemma_keys_said(
    last: formal::Json,
    input: formal::Json,
    taken: formal::Json,
    keys: Seq<Term>,
    params: Seq<(String, Term)>,
    strict: bool,
)
    requires
        keys.len() == params.len(),
        forall|i: int|
            0 <= i < keys.len() ==> (#[trigger] params[i]).0@ == param(i) && params[i].1 == keys[i],
        forall|p: means::Plan| #[trigger]
            says_plan(last, p) ==> (p matches means::Plan::Apply {
                input: read,
                params: said,
                plan,
                left,
                max,
                ..
            } && {
                &&& says_plan(input, *read)
                &&& left == !strict
                &&& max is None
                &&& said.len() == params.len()
                &&& forall|i: int|
                    0 <= i < said.len() ==> (#[trigger] said[i]).0 == params[i].0@ && says_term(
                        params[i].1.formal(),
                        said[i].1,
                    )
                &&& says_plan(taken, *plan)
            }),
    ensures
        forall|p: means::Plan| #[trigger]
            says_plan(last, p) ==> (p matches means::Plan::Apply {
                input: read,
                params: said,
                plan,
                left,
                max,
                ..
            } && {
                &&& says_plan(input, *read)
                &&& left == !strict
                &&& max is None
                &&& params_of(said, keys)
                &&& says_plan(taken, *plan)
            }),
{
    assert forall|p: means::Plan| #[trigger] says_plan(last, p) implies (
    p matches means::Plan::Apply { input: read, params: said, plan, left, max, .. } && {
        &&& says_plan(input, *read)
        &&& left == !strict
        &&& max is None
        &&& params_of(said, keys)
        &&& says_plan(taken, *plan)
    }) by {
        if let means::Plan::Apply { params: said, .. } = p {
            assert forall|i: int| 0 <= i < keys.len() implies (#[trigger] said[i]).0 == param(i)
                && says_term(keys[i].formal(), said[i].1) by {
                assert(said[i].0 == params[i].0@);
                assert(params[i].1 == keys[i]);
            }
        }
    }
}

/// The nodes of the step give the events that a row of the file meets.
#[verifier::spinoff_prover]
proof fn lemma_lookup(
    h: How,
    last: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    cond: crate::form::Predicate,
    file: Text,
    columns: Seq<Text>,
    fields: Seq<Text>,
    none: Seq<Text>,
    keys: Seq<Term>,
    strict: bool,
)
    requires
        flows(input, names, s, may),
        s.by == super::super::super::flow::ways::by_keys(Seq::empty(), false),
        forall|g: Ground| #[trigger]
            (names.given)(g) ==> super::super::super::flow::vendors(g) && text_files(g),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(last, p) && #[trigger] has_plans(w, names) ==> looks_in(
                p,
                input,
                w,
                cond,
                file,
                keys,
                strict,
            ),
        keys_all(h, cond, columns),
        keyed(fields, columns),
        none.len() == 0,
        all_worth(names, s.query, s.cols, keys, fields),
    ensures
        flows(
            last,
            names,
            s,
            behind(
                may,
                looked_up(
                    file_rows(file),
                    filtering(h, fields, columns, none, strict),
                    false,
                    "_now"@,
                    false,
                ),
            ),
        ),
{
    let t = filtering(h, fields, columns, none, strict);
    let stage = looked_up(file_rows(file), t, false, "_now"@, false);
    assert(an_order(s.by)) by {
        assert forall|g: Ground, a: Record, b: Record| #[trigger] (s.by)(g, a, b) by {}
    }
    assert forall|g: Ground, events: super::super::super::stages::Events|
        (names.given)(g) implies #[trigger] gives_filtered(
        stage,
        g,
        events,
        met_in(h, file, columns, fields, strict),
    ) by {
        assert(text_files(g));
        assert forall|i: int, n: Text| 0 <= i < (g.env.references)(file).len() implies one_string(
            #[trigger] value_at(stored(#[trigger] (g.env.references)(file)[i]), n),
        ) by {
            reveal(super::super::super::flow::text_files);
            assert(super::super::super::flow::a_text(
                value_at(stored((g.env.references)(file)[i]), n),
            ));
        }
        lemma_matched_stage(h, g, events, file, t, fields, columns, "_now"@);
        let one = |e: super::super::super::stages::Event|
            met_in(h, file, columns, fields, strict)(g, e);
        let two = |e: super::super::super::stages::Event|
            !strict || !unmatched(
                h.mode,
                folding(h, g.env),
                (g.env.references)(file),
                columns,
                fields,
                e,
            );
        assert(one =~= two);
    }
    lemma_matched_flows(
        h,
        last,
        input,
        names,
        s,
        may,
        stage,
        cond,
        file,
        columns,
        fields,
        keys,
        strict,
    );
}

/// The parameters of the calls of this form.
spec fn matched_parameters() -> Seq<Text> {
    seq!["file"@, "field"@, "column"@, "include"@, "mode"@, "ignoreCase"@, "strict"@]
}

/// Where no argument is of a parameter, it has none.
proof fn lemma_not_written(args: Seq<(Text, Arg)>, name: Text)
    requires
        of_parameters(args, matched_parameters()),
        !matched_parameters().contains(name),
    ensures
        argument(args, name) is None,
    decreases args.len(),
{
    if args.len() > 0 {
        let rest = args.skip(1);
        assert(matched_parameters().contains(args[0].0));
        assert forall|i: int| 0 <= i < rest.len() implies matched_parameters().contains(
            (#[trigger] rest[i]).0,
        ) by {
            assert(rest[i] == args[i + 1]);
        }
        lemma_not_written(rest, name);
    }
}

/// That a call is of the form of this module: `match()` of a file with `include=[]`, by
/// these fields and columns, each other argument as it is unless told.
#[verifier::opaque]
spec fn is_matched(
    h: How,
    query: Text,
    call: Call,
    file: Text,
    fields: Seq<Text>,
    columns: Seq<Text>,
    none: Seq<Text>,
    strict: bool,
) -> bool {
    &&& call.name@ == "match"@
    &&& !call.stray
    &&& of_parameters(args_of(call), matched_parameters())
    &&& once_each(args_of(call))
    &&& (argument(args_of(call), "file"@) matches Some(a) && spelled(a) == Some(file))
    &&& names_given(args_of(call), "field"@) == Some(fields)
    &&& if argument(args_of(call), "column"@) is Some {
        names_given(args_of(call), "column"@) == Some(columns)
    } else {
        columns == fields
    }
    &&& argument(args_of(call), "include"@) is Some
    &&& names_given(args_of(call), "include"@) == Some(none)
    &&& none.len() == 0
    &&& keyed(fields, columns)
    &&& file.len() > 0
    &&& defined_table(query, file) is None
    &&& h.mode is Glob ==> fields.len() == 1
    &&& super::usual_words::mode_said(args_of(call), h.mode)
    &&& switch(args_of(call), "ignoreCase"@, false) == Some(h.ignore)
    &&& switch(args_of(call), "strict"@, true) == Some(strict)
}

/// What the pages say of a `match()` of this form.
#[verifier::spinoff_prover]
proof fn lemma_says_matched(
    h: How,
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    file: Text,
    fields: Seq<Text>,
    columns: Seq<Text>,
    none: Seq<Text>,
    after: Layout,
    strict: bool,
)
    requires
        is_matched(h, query, call, file, fields, columns, none, strict),
    ensures
        join_means(
            query,
            before,
            call,
            depth,
            looked_up(
                file_rows(file),
                filtering(h, fields, columns, none, strict),
                false,
                "_now"@,
                false,
            ),
            after,
        ),
{
    reveal(is_matched);
    reveal(super::usual_words::mode_said);
    reveal(super::usual_words::string_mode);
    let args = args_of(call);
    let four = matched_parameters();
    reveal_strlit("file");
    reveal_strlit("field");
    reveal_strlit("column");
    reveal_strlit("table");
    reveal_strlit("mode");
    reveal_strlit("string");
    reveal_strlit("cidr");
    assert("cidr"@ != "string"@) by {
        assert("cidr"@.len() != "string"@.len());
    }
    reveal_strlit("glob");
    reveal_strlit("ignoreCase");
    reveal_strlit("include");
    reveal_strlit("nrows");
    reveal_strlit("strict");
    reveal_strlit("asArray");
    reveal_strlit("*");
    reveal_strlit("join");
    reveal_strlit("match");
    reveal_strlit("selfJoin");
    reveal_strlit("selfJoinFilter");
    assert("match"@ != "join"@) by {
        assert("match"@.len() != "join"@.len());
    }
    assert("match"@ != "selfJoin"@) by {
        assert("match"@.len() != "selfJoin"@.len());
    }
    assert("match"@ != "selfJoinFilter"@) by {
        assert("match"@.len() != "selfJoinFilter"@.len());
    }
    let others = seq!["table"@, "glob"@, "nrows"@, "asArray"@];
    assert forall|k: int| 0 <= k < others.len() implies argument(
        args,
        #[trigger] others[k],
    ) is None by {
        assert(!four.contains(others[k])) by {
            assert forall|i: int| 0 <= i < four.len() implies four[i] != others[k] by {
                assert(four[i].len() != others[k].len() || four[i][0] != others[k][0]);
            }
        }
        lemma_not_written(args, others[k]);
    }
    assert(argument(args, others[0]) is None);
    assert(argument(args, others[1]) is None);
    assert(argument(args, others[2]) is None);
    assert(argument(args, others[3]) is None);
    let parameters = seq![
        "column"@,
        "field"@,
        "file"@,
        "table"@,
        "glob"@,
        "ignoreCase"@,
        "include"@,
        "mode"@,
        "nrows"@,
        "strict"@,
    ];
    assert forall|k: int| 0 <= k < args.len() implies parameters.contains(
        (#[trigger] args[k]).0,
    ) by {
        assert(four.contains(args[k].0));
        let j = choose|j: int| 0 <= j < four.len() && four[j] == args[k].0;
        assert(parameters[2] == four[0] && parameters[1] == four[1] && parameters[0] == four[2]
            && parameters[6] == four[3] && parameters[7] == four[4] && parameters[5] == four[5]
            && parameters[9] == four[6]);
    }
    assert(of_parameters(args, parameters));
    assert(!none.contains("*"@));
    let rows = file_rows(file);
    assert(rows_tried(rows));
    reveal_with_fuel(super::super::super::stages::read::joins::match_says, 2);
    reveal_with_fuel(super::super::super::stages::read::joins::named_rows, 2);
}

/// The parameters of a call of more rows than one.
spec fn many_parameters() -> Seq<Text> {
    seq!["file"@, "field"@, "column"@, "include"@, "mode"@, "ignoreCase"@, "strict"@, "nrows"@]
}

/// Where no argument is of a parameter, it has none.
proof fn lemma_not_many(args: Seq<(Text, Arg)>, name: Text)
    requires
        of_parameters(args, many_parameters()),
        !many_parameters().contains(name),
    ensures
        argument(args, name) is None,
    decreases args.len(),
{
    if args.len() > 0 {
        let rest = args.skip(1);
        assert(many_parameters().contains(args[0].0));
        assert forall|i: int| 0 <= i < rest.len() implies many_parameters().contains(
            (#[trigger] rest[i]).0,
        ) by {
            assert(rest[i] == args[i + 1]);
        }
        lemma_not_many(rest, name);
    }
}

/// That a call is of the form with `nrows`: as the one without, and these rows.
#[verifier::opaque]
spec fn is_many(
    h: How,
    query: Text,
    call: Call,
    file: Text,
    fields: Seq<Text>,
    columns: Seq<Text>,
    none: Seq<Text>,
    strict: bool,
    n: nat,
) -> bool {
    &&& call.name@ == "match"@
    &&& !call.stray
    &&& of_parameters(args_of(call), many_parameters())
    &&& once_each(args_of(call))
    &&& (argument(args_of(call), "file"@) matches Some(a) && spelled(a) == Some(file))
    &&& names_given(args_of(call), "field"@) == Some(fields)
    &&& if argument(args_of(call), "column"@) is Some {
        names_given(args_of(call), "column"@) == Some(columns)
    } else {
        columns == fields
    }
    &&& argument(args_of(call), "include"@) is Some
    &&& names_given(args_of(call), "include"@) == Some(none)
    &&& none.len() == 0
    &&& keyed(fields, columns)
    &&& file.len() > 0
    &&& defined_table(query, file) is None
    &&& h.mode is Glob ==> fields.len() == 1
    &&& super::usual_words::mode_said(args_of(call), h.mode)
    &&& switch(args_of(call), "ignoreCase"@, false) == Some(h.ignore)
    &&& switch(args_of(call), "strict"@, true) == Some(strict)
    &&& rows_given(args_of(call), false) == Some(n)
}

/// What the pages say of such a `match()`.
#[verifier::spinoff_prover]
proof fn lemma_says_many(
    h: How,
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    file: Text,
    fields: Seq<Text>,
    columns: Seq<Text>,
    none: Seq<Text>,
    after: Layout,
    strict: bool,
    n: nat,
)
    requires
        is_many(h, query, call, file, fields, columns, none, strict, n),
    ensures
        join_means(
            query,
            before,
            call,
            depth,
            looked_up(
                file_rows(file),
                copying(h, fields, columns, none, strict, n),
                false,
                "_now"@,
                false,
            ),
            after,
        ),
{
    reveal(is_many);
    reveal(super::usual_words::mode_said);
    reveal(super::usual_words::string_mode);
    let args = args_of(call);
    let four = many_parameters();
    reveal_strlit("file");
    reveal_strlit("field");
    reveal_strlit("column");
    reveal_strlit("table");
    reveal_strlit("mode");
    reveal_strlit("string");
    reveal_strlit("cidr");
    assert("cidr"@ != "string"@) by {
        assert("cidr"@.len() != "string"@.len());
    }
    reveal_strlit("glob");
    reveal_strlit("ignoreCase");
    reveal_strlit("include");
    reveal_strlit("nrows");
    reveal_strlit("strict");
    reveal_strlit("asArray");
    reveal_strlit("*");
    reveal_strlit("join");
    reveal_strlit("match");
    reveal_strlit("selfJoin");
    reveal_strlit("selfJoinFilter");
    assert("match"@ != "join"@) by {
        assert("match"@.len() != "join"@.len());
    }
    assert("match"@ != "selfJoin"@) by {
        assert("match"@.len() != "selfJoin"@.len());
    }
    assert("match"@ != "selfJoinFilter"@) by {
        assert("match"@.len() != "selfJoinFilter"@.len());
    }
    let others = seq!["table"@, "glob"@, "asArray"@];
    assert forall|k: int| 0 <= k < others.len() implies argument(
        args,
        #[trigger] others[k],
    ) is None by {
        assert(!four.contains(others[k])) by {
            assert forall|i: int| 0 <= i < four.len() implies four[i] != others[k] by {
                assert(four[i].len() != others[k].len() || four[i][0] != others[k][0]);
            }
        }
        lemma_not_many(args, others[k]);
    }
    assert(argument(args, others[0]) is None);
    assert(argument(args, others[1]) is None);
    assert(argument(args, others[2]) is None);
    let parameters = seq![
        "column"@,
        "field"@,
        "file"@,
        "table"@,
        "glob"@,
        "ignoreCase"@,
        "include"@,
        "mode"@,
        "nrows"@,
        "strict"@,
    ];
    assert forall|k: int| 0 <= k < args.len() implies parameters.contains(
        (#[trigger] args[k]).0,
    ) by {
        assert(four.contains(args[k].0));
        let j = choose|j: int| 0 <= j < four.len() && four[j] == args[k].0;
        assert(parameters[2] == four[0] && parameters[1] == four[1] && parameters[0] == four[2]
            && parameters[6] == four[3] && parameters[7] == four[4] && parameters[5] == four[5]
            && parameters[9] == four[6] && parameters[8] == four[7]);
    }
    assert(of_parameters(args, parameters));
    assert(!none.contains("*"@));
    let rows = file_rows(file);
    assert(rows_tried(rows));
    reveal_with_fuel(super::super::super::stages::read::joins::match_says, 2);
    reveal_with_fuel(super::super::super::stages::read::joins::named_rows, 2);
}

/// The plan that gives the empty row for each of the first rows of the file that the test
/// takes.
proof fn lemma_picks_rows(
    w: World,
    p: means::Plan,
    j_ref: formal::Json,
    b_ref: formal::Json,
    columns: Seq<String>,
    file: Text,
    cond: crate::form::Predicate,
    j_filter: formal::Json,
    b_filter: formal::Json,
    j_keep: formal::Json,
    b_keep: formal::Json,
    most: u32,
    order: Order,
    b_map: formal::Json,
    set: Seq<(String, Term)>,
    keep: Seq<String>,
)
    requires
        says_plan(b_map, p),
        is_node(
            b_ref,
            "reference"@,
            seq![("name"@, formal::Json::Str(file)), ("columns"@, each(columns))],
        ),
        forall|q: means::Plan| #[trigger] says_plan(j_ref, q) ==> says_plan(b_ref, q),
        forall|q: means::Plan| #[trigger]
            says_plan(b_filter, q) ==> (q matches means::Plan::Filter { input, condition }
                && says_plan(j_ref, *input) && says(cond.formal(), condition)),
        forall|q: means::Plan| #[trigger] says_plan(j_filter, q) ==> says_plan(b_filter, q),
        order.0@.len() == 0,
        is_node(
            b_keep,
            "keep"@,
            seq![
                ("input"@, j_filter),
                ("n"@, most.formal()),
                ("per"@, each(Seq::<Term>::empty())),
                ("order"@, order.formal()),
            ],
        ),
        forall|q: means::Plan| #[trigger] says_plan(j_keep, q) ==> says_plan(b_keep, q),
        is_node(
            b_map,
            "map"@,
            seq![("input"@, j_keep), ("set"@, each_pair(set)), ("keep"@, each(keep))],
        ),
        set.len() == 0,
        keep.len() == 0,
    ensures
        picks_many(w, p, cond, file, most as nat),
{
    lemma_projects(b_map, j_keep, set, keep, p);
    assert(keep.map_values(|n: String| n@) =~= Seq::<Text>::empty());
    let kept_plan = *p->Map_input;
    assert(says_plan(b_keep, kept_plan));
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("n");
    reveal_strlit("per");
    reveal_strlit("order");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("ties");
    reveal_strlit("past");
    let of = seq![
        ("input"@, j_filter),
        ("n"@, most.formal()),
        ("per"@, each(Seq::<Term>::empty())),
        ("order"@, order.formal()),
    ];
    lemma_node(b_keep, "keep"@, of);
    assert(of[0].0 == "input"@ && of[1].0 == "n"@ && of[2].0 == "per"@ && of[3].0 == "order"@);
    lemma_keep_says(b_keep, kept_plan);
    assert(opentide_semantics::canonical::get(b_keep, "list_key"@) is None);
    assert(opentide_semantics::canonical::get(b_keep, "missing_key"@) is None);
    assert(opentide_semantics::canonical::get(b_keep, "ties"@) is None);
    assert(opentide_semantics::canonical::get(b_keep, "past"@) is None);
    lemma_count(most, kept_plan->Keep_n);
    lemma_order(order, kept_plan->Keep_order);
    assert(kept_plan->Keep_order->Set_0 =~= Seq::<means::OrderKey>::empty());
    let filtered = *kept_plan->Keep_input;
    let reference = *filtered->Filter_input;
    assert(says_plan(b_ref, reference));
    lemma_reference(b_ref, file, each(columns), reference);
}

} // verus!

/// The file, the fields and the columns of a call, whether `mode` is "cidr" or "glob", and
/// `ignoreCase` and `strict`.
type ManyRows<'a> = (
    &'a String,
    Vec<String>,
    Vec<String>,
    (bool, bool),
    (bool, bool),
    u32,
);
type FileAndKeys<'a> = (
    &'a String,
    Vec<String>,
    Vec<String>,
    (bool, bool),
    (bool, bool),
);

#[verus_verify]
impl Lowerer<'_> {
    /// The file, the fields and the columns of a `match()` of the form of this module.
    #[verus_spec(r =>
        ensures
            r matches Some((file, fields, columns, mode, words)) ==> fields@.len() == columns@.len() > 0
                && cols.kept().1 =~= Seq::empty()
                && keyed(texts_of(fields@), texts_of(columns@))
                && is_matched(How { mode: mode_of(mode.0, mode.1), ignore: words.0 }, self.query@, *call, file@, texts_of(fields@), texts_of(columns@), Seq::empty(), words.1),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn matched_asked<'a>(
        &self,
        call: &'a Call,
        cols: &super::super::super::Columns,
    ) -> Option<FileAndKeys<'a>> {
        let parameters = [
            "file",
            "field",
            "column",
            "include",
            "mode",
            "ignoreCase",
            "strict",
        ];
        if call.name.as_str() != "match"
            || call.stray
            || !each_once(call, &parameters)
            || !cols.sorted.is_empty()
        {
            return None;
        }
        let strict = switched(call, "strict", true)?;
        let (cidr, glob, ignore) = super::usual_words::mode_written(call)?;
        let file_arg = given(call, "file")?;
        let file = text_written(file_arg)?;
        if given(call, "field").is_none() || given(call, "include").is_none() {
            return None;
        }
        let fields = names_written(call, "field")?;
        let columns = if given(call, "column").is_some() {
            names_written(call, "column")
        } else {
            names_written(call, "field")
        };
        let columns = columns?;
        let include = names_written(call, "include")?;
        // "mode=glob does not support multi-column matching" (functions-match).
        if fields.is_empty()
            || columns.len() != fields.len()
            || !include.is_empty()
            || (glob && fields.len() != 1)
        {
            return None;
        }
        if file.as_str().unicode_len() == 0
            || !all_named(&fields)
            || !all_named(&columns)
            || self.tables.contains_key(file)
            || self.defines_table(file.as_str())
        {
            return None;
        }
        proof! {
            reveal(is_matched);
            reveal_strlit("match");
            assert(parameters@.map_values(|one: &str| one@) =~= seq!["file"@, "field"@, "column"@, "include"@, "mode"@, "ignoreCase"@, "strict"@]);
            assert(texts_of(include@) =~= Seq::<Text>::empty());
            if argument(args_of(*call), "column"@) is None {
                assert(names_given(args_of(*call), "field"@) == Some(texts_of(columns@)));
                assert(names_given(args_of(*call), "field"@) == Some(texts_of(fields@)));
            }
        }
        Some((file, fields, columns, (cidr, glob), (ignore, strict)))
    }

    /// `match()` of the form of this module. Whether the call is of it; where it is not, the
    /// flow and the plans are as they were.
    #[verus_spec(r =>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    (join_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn matched_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        proof_decl! {
            let ghost (query, depth, before) = (self.query@, self.depth as nat, flow.cols.layout());
            let ghost (was, plans, start) = (flow.may(), self.plans(), *flow);
        }
        let Some((file, fields, columns, mode, (ignore, strict))) =
            self.matched_asked(call, &flow.cols)
        else {
            return false;
        };

        proof_decl! { let ghost input = flow.plan.formal(); }
        let main = std::mem::replace(&mut flow.plan, Plan::named(""));

        let (params, tests) = self.keys_of(&fields, &columns, &flow.cols, mode, ignore, at);
        proof_decl! {
            let ghost keys = Seq::new(params@.len(), |i: int| params@[i].1);
            let ghost params_said = params@;
        }
        proof_decl! { let ghost h = How { mode: mode_of(mode.0, mode.1), ignore: ignore }; }
        proof_with! { Ghost(h), Ghost(texts_of(columns@)) }
        let test = self.all_keys(tests, at);
        proof_decl! { let ghost cond = test; }
        let inner = self.one_row_of(file, &columns, test, false, at);
        proof_decl! { let ghost taken = inner.formal(); }
        flow.plan = self.kept_keys(main, params, inner, strict, at);

        proof! {
            let (file_, field_, column) = (file@, texts_of(fields@), texts_of(columns@));
            let none = Seq::<Text>::empty();
            let shape = start.shape(query);
            let stage = looked_up(file_rows(file_), filtering(h, field_, column, none, strict), false, "_now"@, false);
            let last = flow.plan.formal();
            assert(self.plans() == plans);
            lemma_plans_vendors(*self);
            lemma_plans_files(*self);

            assert(shape.query == query && shape.cols == start.cols.layout());
            assert(start.cols.kept().1 =~= Seq::empty());
            assert(shape.by == super::super::super::flow::ways::by_keys(Seq::empty(), false));
            assert(flows(input, plans, shape, was));
            assert forall|i: int| 0 <= i < keys.len() implies worth_there(
                plans,
                query,
                shape.cols,
                #[trigger] keys[i],
                field_of(field_[i]),
            ) by {
                assert(params_said[i].1 == keys[i]);
                assert(field_[i] == fields@[i]@);
                lemma_worth_there(plans, query, shape.cols, keys[i], field_of(field_[i]));
            }
            lemma_keys_said(last, input, taken, keys, params_said, strict);
            lemma_look_in(last, input, taken, plans, cond, file_, keys, strict);
            lemma_lookup(h, last, input, plans, shape, was, cond, file_, column, field_, none, keys, strict);
            flow.said@ = behind(was, stage);
            lemma_behind_closed(was, stage);

            // The stage is what the pages say of the call.
            lemma_says_matched(h, query, before, *call, depth, file_, field_, column, none, flow.cols.layout(), strict);
        }
        true
    }
}

/// The number that `nrows` asks of `match()`: "max" is 500.
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> n > 0 && rows_given(args_of(*call), false) == Some(n as nat),
)]
fn rows_asked_for(call: &Call) -> Option<u32> {
    let arg = given(call, "nrows")?;
    let text = text_written(arg)?;
    proof! { reveal_strlit("max"); }
    if text.as_str() == "max" {
        return Some(500);
    }
    let (_, n) = super::joined_args::number_written(call, "nrows", 1, 500)?;
    if n == 0 {
        return None;
    }
    Some(n)
}

#[verus_verify]
impl Lowerer<'_> {
    /// The plan that gives the empty row for each of the first `most` rows of the file that
    /// the test takes.
    #[verus_spec(r =>
        ensures
            forall|w: World, p: means::Plan| #[trigger]
                says_plan(r.formal(), p) ==> #[trigger] picks_many(w, p, test, file@, most as nat),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn some_rows_of(
        &self,
        file: &str,
        columns: &[String],
        test: Predicate,
        most: u32,
        at: ByteSpan,
    ) -> Plan {
        proof_decl! { let ghost cond = test; }
        let mut held: Vec<String> = Vec::new();
        let mut c = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= columns@.len(),
            decreases columns@.len() - c,
        ))]
        while c < columns.len() {
            held.push(columns[c].clone());
            c += 1;
        }
        proof_decl! { let ghost held_columns = held@; }
        let rows = Plan::reference(file, held);
        proof_decl! { let ghost b_ref = rows.formal(); }
        let rows = placed::plan(&self.s, rows, at);
        proof_decl! { let ghost j_ref = rows.formal(); }

        let met = rows.filter(test);
        proof_decl! { let ghost b_filter = met.formal(); }
        let met = placed::plan(&self.s, met, at);
        proof_decl! { let ghost j_filter = met.formal(); }

        let order = Order(Vec::new());
        proof_decl! { let ghost no_keys = order; }
        let first = met.keep(Limit::stated(most), Keys::None, order);
        proof_decl! { let ghost b_keep = first.formal(); }
        proof! {
            let from = j_filter;
            assert(seq![("input"@, from), ("n"@, most.formal()), ("per"@, each(Seq::<Term>::empty()))]
                + Seq::<(Seq<char>, formal::Json)>::empty() + seq![("order"@, no_keys.formal())] =~= seq![
                ("input"@, from),
                ("n"@, most.formal()),
                ("per"@, each(Seq::<Term>::empty())),
                ("order"@, no_keys.formal()),
            ]);
        }
        let first = placed::plan(&self.s, first, at);
        proof_decl! { let ghost j_keep = first.formal(); }

        let set: Vec<(String, Term)> = Vec::new();
        proof_decl! { let ghost set_said = set@; }
        let none: Vec<String> = Vec::new();
        proof_decl! { let ghost none_said = none@; }
        let made = first.project(set, none);
        proof_decl! { let ghost b_map = made.formal(); }
        let made = placed::plan(&self.s, made, at);
        proof! {
            assert forall|w: World, p: means::Plan| #[trigger]
                says_plan(made.formal(), p) implies #[trigger] picks_many(w, p, cond, file@, most as nat) by {
                assert(says_plan(b_map, p));
                lemma_picks_rows(w, p, j_ref, b_ref, held_columns, file@, cond, j_filter, b_filter, j_keep, b_keep, most, no_keys, b_map, set_said, none_said);
            }
        }
        made
    }

    /// The file, the fields, the columns and the rows of a `match()` with an empty `include`
    /// and `nrows`.
    #[verus_spec(r =>
        ensures
            r matches Some((file, fields, columns, mode, words, most)) ==> fields@.len() == columns@.len() > 0
                && cols.kept().1 =~= Seq::empty()
                && most > 0
                && keyed(texts_of(fields@), texts_of(columns@))
                && is_many(How { mode: mode_of(mode.0, mode.1), ignore: words.0 }, self.query@, *call, file@, texts_of(fields@), texts_of(columns@), Seq::empty(), words.1, most as nat),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn many_asked<'a>(
        &self,
        call: &'a Call,
        cols: &super::super::super::Columns,
    ) -> Option<ManyRows<'a>> {
        let parameters = [
            "file",
            "field",
            "column",
            "include",
            "mode",
            "ignoreCase",
            "strict",
            "nrows",
        ];
        if call.name.as_str() != "match"
            || call.stray
            || !each_once(call, &parameters)
            || !cols.sorted.is_empty()
        {
            return None;
        }
        let most = rows_asked_for(call)?;
        let strict = switched(call, "strict", true)?;
        let (cidr, glob, ignore) = super::usual_words::mode_written(call)?;
        let file_arg = given(call, "file")?;
        let file = text_written(file_arg)?;
        if given(call, "field").is_none() || given(call, "include").is_none() {
            return None;
        }
        let fields = names_written(call, "field")?;
        let columns = if given(call, "column").is_some() {
            names_written(call, "column")
        } else {
            names_written(call, "field")
        };
        let columns = columns?;
        let include = names_written(call, "include")?;
        // "mode=glob does not support multi-column matching" (functions-match).
        if fields.is_empty()
            || columns.len() != fields.len()
            || !include.is_empty()
            || (glob && fields.len() != 1)
        {
            return None;
        }
        if file.as_str().unicode_len() == 0
            || !all_named(&fields)
            || !all_named(&columns)
            || self.tables.contains_key(file)
            || self.defines_table(file.as_str())
        {
            return None;
        }
        proof! {
            reveal(is_many);
            reveal_strlit("match");
            assert(parameters@.map_values(|one: &str| one@) =~= seq!["file"@, "field"@, "column"@, "include"@, "mode"@, "ignoreCase"@, "strict"@, "nrows"@]);
            assert(texts_of(include@) =~= Seq::<Text>::empty());
            if argument(args_of(*call), "column"@) is None {
                assert(names_given(args_of(*call), "field"@) == Some(texts_of(columns@)));
                assert(names_given(args_of(*call), "field"@) == Some(texts_of(fields@)));
            }
        }
        Some((file, fields, columns, (cidr, glob), (ignore, strict), most))
    }

    /// `match()` with an empty `include` and `nrows`. Whether the call is of that form; where
    /// it is not, the flow and the plans are as they were.
    #[verus_spec(r =>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    (join_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn copied_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        proof_decl! {
            let ghost (query, depth, before) = (self.query@, self.depth as nat, flow.cols.layout());
            let ghost (was, plans, start) = (flow.may(), self.plans(), *flow);
        }
        let Some((file, fields, columns, mode, (ignore, strict), most)) =
            self.many_asked(call, &flow.cols)
        else {
            return false;
        };

        proof_decl! { let ghost input = flow.plan.formal(); }
        let main = std::mem::replace(&mut flow.plan, Plan::named(""));

        let (params, tests) = self.keys_of(&fields, &columns, &flow.cols, mode, ignore, at);
        proof_decl! {
            let ghost keys = Seq::new(params@.len(), |i: int| params@[i].1);
            let ghost params_said = params@;
        }
        proof_decl! { let ghost h = How { mode: mode_of(mode.0, mode.1), ignore: ignore }; }
        proof_with! { Ghost(h), Ghost(texts_of(columns@)) }
        let test = self.all_keys(tests, at);
        proof_decl! { let ghost cond = test; }
        let inner = self.some_rows_of(file, &columns, test, most, at);
        proof_decl! { let ghost taken = inner.formal(); }
        flow.plan = self.kept_keys(main, params, inner, strict, at);

        proof! {
            let (file_, field_, column) = (file@, texts_of(fields@), texts_of(columns@));
            let none = Seq::<Text>::empty();
            let n = most as nat;
            let shape = start.shape(query);
            let stage = looked_up(file_rows(file_), copying(h, field_, column, none, strict, n), false, "_now"@, false);
            let last = flow.plan.formal();
            assert(self.plans() == plans);
            lemma_plans_vendors(*self);
            lemma_plans_files(*self);

            assert(shape.query == query && shape.cols == start.cols.layout());
            assert(start.cols.kept().1 =~= Seq::empty());
            assert(shape.by == super::super::super::flow::ways::by_keys(Seq::empty(), false));
            assert(flows(input, plans, shape, was));
            assert forall|i: int| 0 <= i < keys.len() implies worth_there(
                plans,
                query,
                shape.cols,
                #[trigger] keys[i],
                field_of(field_[i]),
            ) by {
                assert(params_said[i].1 == keys[i]);
                assert(field_[i] == fields@[i]@);
                lemma_worth_there(plans, query, shape.cols, keys[i], field_of(field_[i]));
            }
            lemma_keys_said(last, input, taken, keys, params_said, strict);
            lemma_look_many(last, input, taken, plans, cond, file_, keys, strict, n);
            lemma_copied_lookup(h, last, input, plans, shape, was, cond, file_, column, field_, none, keys, strict, n);
            flow.said@ = behind(was, stage);
            lemma_behind_closed(was, stage);

            // The stage is what the pages say of the call.
            lemma_says_many(h, query, before, *call, depth, file_, field_, column, none, flow.cols.layout(), strict, n);
        }
        true
    }
}
