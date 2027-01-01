//! `rename`: each pair moves one column, and is asked of the row as those before left it.
//!
//! What is proved: after `n` pairs the table has the columns that `rename_layout` gives after `n`,
//! and the rows that `rename_row` gives, as far as a search sees them ([`near`]). A pair whose old
//! name comes again later changes nothing.
//!
//! The event's own time that a pair moves stays in the module's row as `$time`, where the meaning
//! takes it away: no later stage reads it, and the order that the rows run in still does.
//!
//! Left out of what is said, by name ([`told_rename`]):
//! - a name with a `*`;
//! - pairs that meet ([`meets`]): one writes the name that an earlier one moves. Splunk then goes
//!   by the names, and by what the rows hold.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::names_it;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{find, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Record, Text, Value, column as column_at, one, own as is_own, with,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Lowering;
use super::assigned::has_char;
#[cfg(verus_keep_ghost)]
use super::cells::{
    cell, is_plain_row, lemma_column_of, lemma_filters_agree, lemma_left_row, lemma_one_twice,
    lemma_put, lemma_reads_itself, lemma_same_row, lemma_time_names, lemma_written,
};
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::expression::as_splunk_holds;
#[cfg(verus_keep_ghost)]
use super::expression::cut_free;
#[cfg(verus_keep_ghost)]
use super::flows::{
    asks_of, cols_of, flows, goes_on, is_among, is_given, is_row, is_run, lemma_eased,
    lemma_goes_on_after, lemma_goes_on_itself, lemma_goes_on_same, lemma_mapped_flow,
    lemma_wider_flow, made_flow, names, names_field, rows_in,
};
#[cfg(verus_keep_ghost)]
use super::held::{is_flat, laid_out};
#[cfg(verus_keep_ghost)]
use super::kept::{goes_with, holds_after, lemma_row_after};
#[cfg(verus_keep_ghost)]
use super::laid::runs_like;
#[cfg(verus_keep_ghost)]
use super::mapped::{
    lemma_made_row, lemma_maps, lemma_maps_dropping, lemma_maps_made, made_row, maps, no_names,
    sets,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    one_star, rename_items, rename_layout, rename_row, rename_said, renamed_again, renamed_layout,
    renamed_row, renames_said, same_row, same_rows, starred, without,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, command, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Layout, can_hold, column_of, is_arrival, known_of, place_of};
#[cfg(verus_keep_ghost)]
use super::names::lemma_named_back;
use super::pins::pinned;
#[cfg(verus_keep_ghost)]
use super::pins::{
    flow_alike, is_held, is_read, lemma_alike_row, lemma_pinned_flow, lemma_pinned_keys,
    lemma_set_row, loosely, pins, row_alike, runs_by_none, set_layout,
};
#[cfg(verus_keep_ghost)]
use super::plain::{Does, Stage};
#[cfg(verus_keep_ghost)]
use super::staged::{given, stage_said, told_stage};
#[cfg(verus_keep_ghost)]
use super::stopped::{carries, lemma_carries_eased, lemma_carries_through};
#[cfg(verus_keep_ghost)]
use super::table::Running;
#[cfg(verus_keep_ghost)]
use super::table::reads;
use super::table::{Clock, Table, own};
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::worth;

verus! {

// ---- What is said
/// Whether an item writes the name that an earlier one, which counts, moves.
pub(in crate::spl) open spec fn meets(items: Seq<(Text, Text)>) -> bool {
    exists|i: int, j: int|
        0 <= i < j < items.len() && #[trigger] items[i].0 == #[trigger] items[j].1
            && !renamed_again(items, i)
}

/// Whether something is said of a `rename` of these items.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_rename(items: Seq<(Text, Text)>) -> bool {
    &&& whole_items(items)
    &&& !meets(items)
}

/// Whether there are items, and each has two names with a character and no `*`.
pub(in crate::spl) open spec fn whole_items(items: Seq<(Text, Text)>) -> bool {
    &&& items.len() > 0
    &&& forall|i: int|
        0 <= i < items.len() ==> {
            let one = #[trigger] items[i];
            one.0.len() > 0 && one.1.len() > 0 && !starred(one.0) && !starred(one.1)
        }
}

/// Whether two rows are one to a search whose columns are `cols`.
pub(in crate::spl) open spec fn near(cols: Layout, a: Record, b: Record) -> bool {
    &&& is_plain_row(a)
    &&& is_plain_row(b)
    &&& forall|name: Text| !is_own(name) ==> #[trigger] cell(a, name) == cell(b, name)
    &&& cols.clock is Own ==> cell(a, "$time"@) == cell(b, "$time"@)
    &&& is_arrival(cols, "_indextime"@) ==> cell(a, "$arrived"@) == cell(b, "$arrived"@)
}

/// Whether a table has the rows of another after the first `n` items.
pub(in crate::spl) open spec fn after_some(
    items: Seq<(Text, Text)>,
    n: nat,
    before: Flow,
    f: Flow,
) -> bool {
    &&& f.cols == rename_layout(before.cols, items, n)
    &&& f.rows.len() == before.rows.len()
    &&& forall|i: int|
        0 <= i < f.rows.len() ==> near(
            f.cols,
            #[trigger] f.rows[i],
            rename_row(before.cols, items, n, before.rows[i]),
        )
}

/// The tables after the first `n` items.
pub(in crate::spl) open spec fn so_far(
    items: Seq<(Text, Text)>,
    n: nat,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        exists|before: Flow| #[trigger] may(g, before) && after_some(items, n, before, f)
}

/// The columns that the module takes away: the one that is moved, but for the event's own time.
pub(in crate::spl) open spec fn gone(cols: Layout, old: Text) -> means::Naming {
    if place_of(cols, old) == column_of(old) {
        means::Naming { names: seq![column_of(old)], like: Seq::empty() }
    } else {
        no_names()
    }
}

/// What is said of a table with one column moved: the plan of `pin`, which is the table or the
/// table with its keys kept, with the column under its new name.
pub(in crate::spl) open spec fn moved_from(
    table: Table,
    pin: Table,
    old: Text,
    new: Text,
    term: Term,
    r: Table,
) -> bool {
    let cols = cols_of(table);
    &&& pins(table, pin) || pin == table && runs_by_none(
        table.order,
        seq![column_of(old), column_of(new)],
    )
    &&& cols_of(r) == renamed_layout(cols, old, new)
    &&& r.order == pin.order
    &&& reads(term, place_of(cols, old))
    &&& maps(
        r.plan.formal(),
        pin.plan.formal(),
        seq![(column_of(new), term.formal())],
        None,
        gone(cols, old),
    )
}

} // verus!

// ---- The code
/// Whether there are pairs, and each has two names with a character and no `*`.
#[verus_spec(r => ensures r == whole_items(rename_items(pairs@)))]
fn are_whole(pairs: &[(String, String)]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pairs@.len(),
            forall|k: int| 0 <= k < i ==> {
                let one = #[trigger] rename_items(pairs@)[k];
                one.0.len() > 0 && one.1.len() > 0 && !starred(one.0) && !starred(one.1)
            },
        decreases pairs@.len() - i,
    ))]
    while i < pairs.len() {
        let (old, new) = &pairs[i];
        proof! { assert(rename_items(pairs@)[i as int] == (old@, new@)); }
        if is_nothing(old) || is_nothing(new) || has_char(old, '*') || has_char(new, '*') {
            return false;
        }
        i += 1;
    }
    !pairs.is_empty()
}

/// Whether a text has no character.
#[verus_spec(r => ensures r == (of@.len() == 0))]
fn is_nothing(of: &str) -> bool {
    super::time::characters(of).is_empty()
}

/// Whether a pair comes again later with the same old name.
#[verus_spec(r =>
    requires
        i < pairs@.len(),
    ensures
        r == renamed_again(rename_items(pairs@), i as int),
)]
fn is_again(pairs: &[(String, String)], i: usize) -> bool {
    if i >= pairs.len() {
        return false;
    }
    let mut j = i + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i < j <= pairs@.len(),
            forall|k: int| i < k < j ==> (#[trigger] rename_items(pairs@)[k]).0 != rename_items(pairs@)[i as int].0,
        decreases pairs@.len() - j,
    ))]
    while j < pairs.len() {
        proof! { assert(rename_items(pairs@)[j as int].0 == pairs@[j as int].0@); }
        if pairs[j].0.as_str() == pairs[i].0.as_str() {
            return true;
        }
        j += 1;
    }
    false
}

/// Whether a pair writes the name that an earlier one, which counts, moves.
#[verus_spec(r => ensures r == meets(rename_items(pairs@)))]
fn do_meet(pairs: &[(String, String)]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pairs@.len(),
            forall|a: int, b: int| 0 <= a < i && a < b < pairs@.len() && #[trigger] rename_items(pairs@)[a].0
                == #[trigger] rename_items(pairs@)[b].1 ==> renamed_again(rename_items(pairs@), a),
        decreases pairs@.len() - i,
    ))]
    while i < pairs.len() {
        let mut j = i + 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < pairs@.len(),
                i < j <= pairs@.len(),
                forall|b: int| i < b < j && rename_items(pairs@)[i as int].0
                    == #[trigger] rename_items(pairs@)[b].1 ==> renamed_again(rename_items(pairs@), i as int),
            decreases pairs@.len() - j,
        ))]
        while j < pairs.len() {
            proof! {
                assert(rename_items(pairs@)[j as int].1 == pairs@[j as int].1@);
                assert(rename_items(pairs@)[i as int].0 == pairs@[i as int].0@);
            }
            let same = pairs[j].1.as_str() == pairs[i].0.as_str();
            if same && !is_again(pairs, i) {
                return true;
            }
            j += 1;
        }
        i += 1;
    }
    false
}

/// A table with one column moved.
#[verus_spec(r =>
    requires
        !starred(old@),
    ensures
        exists|pin: Table, term: Term| #[trigger] moved_from(table, pin, old@, new@, term, r),
)]
fn moved(table: Table, old: &str, new: &str) -> Table {
    proof_decl! { let ghost was = table; }
    let read = table.read(old);
    proof_decl! { let ghost term = read; }
    let column = table.column(old);
    let is_time = old == "_time" && matches!(table.clock, Clock::Own) || table.is_arrival(old);
    let lost = vec![own(old), own(new)];
    let mut table = pinned(table, lost.as_slice());
    proof_decl! { let ghost pin = table; }
    table.unset(old);
    table.set(new, column);
    let set = vec![(own(new), read)];
    proof_decl! { let ghost made = set@; }
    let plan = if is_time {
        table.plan.map(set)
    } else {
        let drop = vec![own(old)];
        proof_decl! { let ghost dropped = drop@; }
        let plan = table.plan.replace(set, drop);
        proof! {
            lemma_maps_dropping(plan.formal(), pin.plan.formal(), made, dropped, Seq::empty());
            assert(texts_of(dropped) =~= seq![column_of(old@)]);
            assert(texts_of(Seq::<String>::empty()) =~= Seq::<Text>::empty());
        }
        plan
    };
    let r = Table {
        plan,
        columns: table.columns,
        closed: table.closed,
        clock: table.clock,
        arrival: table.arrival,
        order: table.order,
        listed: table.listed,
    };
    proof! {
        lemma_column_of(old@, old@);
        lemma_time_names();
        if is_time {
            lemma_maps(r.plan.formal(), pin.plan.formal(), made);
        }
        assert(gone(cols_of(was), old@) == if is_time { no_names() } else {
            means::Naming { names: seq![column_of(old@)], like: Seq::empty() }
        });
        assert(texts_of(lost@) =~= seq![column_of(old@), column_of(new@)]);
        assert(sets(made) =~= seq![(column_of(new@), term.formal())]);
        assert(cols_of(r) == renamed_layout(cols_of(was), old@, new@));
        assert(moved_from(was, pin, old@, new@, term, r));
    }
    r
}

/// `rename` of pairs that are whole names and do not meet, each in its turn.
#[verus_spec(r =>
    ensures
        match r {
            Ok(to) => carries(*old(me), table, *final(me), to) && forall|of: Stage, first: bool| #![trigger stage_said(*old(me), table, *final(me), to, of, first)]
                (of.does matches Does::Rename(Some(all)) && all@ == pairs@) ==> stage_said(*old(me), table, *final(me), to, of, first),
            Err(from) => from == table && *final(me) == *old(me) && !told_rename(rename_items(pairs@)),
        },
)]
pub(super) fn renamed(
    me: &mut super::Lowering<'_>,
    pairs: &[(String, String)],
    table: Table,
) -> Result<Table, Table> {
    if !are_whole(pairs) || do_meet(pairs) {
        proof! { reveal(told_rename); }
        return Err(table);
    }
    proof_decl! { let ghost (was, from, items) = (*me, table, rename_items(pairs@)); }
    proof! {
        reveal(told_rename);
        lemma_renamed_none(*me, table, items);
    }
    let mut table = table;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pairs@.len(),
            items == rename_items(pairs@),
            whole_items(items),
            renamed_so_far(was, from, *me, table, items, i as nat),
        decreases pairs@.len() - i,
    ))]
    while i < pairs.len() {
        let (old, new) = &pairs[i];
        proof! { assert(items[i as int] == (old@, new@)); }
        if is_again(pairs, i) {
            proof! { lemma_renamed_same(was, from, *me, table, items, i as nat); }
        } else {
            proof_decl! { let ghost (mid, before) = (*me, table); }
            let bare = moved(table, old, new);
            proof_decl! { let ghost one = bare; }
            table = Table {
                plan: me.session.eased(bare.plan),
                columns: bare.columns,
                closed: bare.closed,
                clock: bare.clock,
                arrival: bare.arrival,
                order: bare.order,
                listed: bare.listed,
            };
            proof! {
                lemma_renamed_more(was, from, mid, before, one, *me, table, items, i as nat);
            }
        }
        i += 1;
    }
    proof! {
        assert forall|of: Stage, first: bool| #![trigger stage_said(was, from, *me, table, of, first)]
            (of.does matches Does::Rename(Some(all)) && all@ == pairs@) implies stage_said(was, from, *me, table, of, first) by {
            lemma_rename(was, from, *me, table, of, first, items);
        }
        reveal(renamed_so_far);
    }
    Ok(table)
}

verus! {

// ---- One row
/// What stands under each name of a row once the meaning has moved a column.
#[verifier::spinoff_prover]
proof fn lemma_renamed_cells(cols: Layout, old: Text, new: Text, row: Record)
    requires
        is_plain_row(row),
        !starred(old),
    ensures
        is_plain_row(renamed_row(cols, old, new, row)),
        forall|n: Text| #[trigger]
            cell(renamed_row(cols, old, new, row), n) == if n == column_of(new) {
                one(cell(row, place_of(cols, old)))
            } else if n == place_of(cols, old) {
                Value::Missing
            } else {
                cell(row, n)
            },
{
    let place = place_of(cols, old);
    let v = one(cell(row, place));
    lemma_reads_itself(row, place);
    lemma_one_twice(cell(row, place));
    let keep = |c: (Text, Value)| c.0 != place;
    lemma_filters_agree(row);
    assert(without(row, place) == row.filter(keep));
    lemma_left_row(row, keep);
    lemma_put(without(row, place), column_of(new), v);
}

/// The same of the row that the module makes.
#[verifier::spinoff_prover]
proof fn lemma_moved_cells(
    cols: Layout,
    old: Text,
    new: Text,
    row: Record,
    set: Seq<(Text, formal::Json)>,
    v: Value,
)
    requires
        is_plain_row(row),
        set.len() == 1 && set[0].0 == column_of(new),
        is_flat(one(v)),
    ensures
        is_plain_row(made_row(row, set, None, gone(cols, old), seq![v])),
        forall|n: Text| #[trigger]
            cell(made_row(row, set, None, gone(cols, old), seq![v]), n) == if n == column_of(new) {
                v
            } else if n == column_of(old) && place_of(cols, old) == column_of(old) {
                Value::Missing
            } else {
                cell(row, n)
            },
{
    lemma_made_row(row, set, None, gone(cols, old), seq![v]);
    let r = made_row(row, set, None, gone(cols, old), seq![v]);
    assert forall|n: Text| #[trigger]
        names_it(gone(cols, old), n) == (n == column_of(old) && place_of(cols, old) == column_of(
            old,
        )) by {
        let one = seq![column_of(old)];
        assert(one[0] == column_of(old));
    }
    assert forall|n: Text| #[trigger]
        cell(r, n) == (if n == column_of(new) {
            v
        } else if n == column_of(old) && place_of(cols, old) == column_of(old) {
            Value::Missing
        } else {
            cell(row, n)
        }) by {
        if n == column_of(new) {
            assert(cell(r, set[0].0) == v);
        } else {
            assert forall|i: int| 0 <= i < set.len() implies (#[trigger] set[i]).0 != n by {}
        }
    }
}

/// Where a pair moves a column of the event's own, the names that are read later are others.
proof fn lemma_places(cols: Layout, old: Text, new: Text)
    requires
        !starred(old),
    ensures
        ({
            let (place, after) = (place_of(cols, old), renamed_layout(cols, old, new));
            &&& place == column_of(old) || place == "$time"@ || place == "$arrived"@
            &&& !is_own(column_of(old)) && !is_own(column_of(new))
            &&& after.clock is Own ==> cols.clock is Own && place != "$time"@
            &&& is_arrival(after, "_indextime"@) ==> is_arrival(cols, "_indextime"@) && place
                != "$arrived"@
        }),
{
    lemma_column_of(old, new);
    lemma_column_of(new, new);
    lemma_time_names();
}

/// Two rows that are one to a search are so once a column is moved in both.
#[verifier::spinoff_prover]
proof fn lemma_near_moved(cols: Layout, old: Text, new: Text, x: Record, y: Record)
    requires
        near(cols, x, y),
        !starred(old),
    ensures
        near(
            renamed_layout(cols, old, new),
            renamed_row(cols, old, new, x),
            renamed_row(cols, old, new, y),
        ),
        one(cell(x, place_of(cols, old))) == one(cell(y, place_of(cols, old))),
{
    hide(renamed_row);
    hide(renamed_layout);
    lemma_time_names();
    lemma_renamed_cells(cols, old, new, x);
    lemma_renamed_cells(cols, old, new, y);
    lemma_places(cols, old, new);
    let place = place_of(cols, old);
    assert(cell(x, place) == cell(y, place)) by {
        if place != column_of(old) {
            reveal(renamed_layout);
        }
    }
    let (p, q) = (renamed_row(cols, old, new, x), renamed_row(cols, old, new, y));
    assert forall|n: Text| !is_own(n) implies #[trigger] cell(p, n) == cell(q, n) by {
        assert(cell(x, n) == cell(y, n));
    }
}

/// And what is one with what is one is one.
proof fn lemma_near_on(cols: Layout, a: Record, b: Record, c: Record)
    requires
        near(cols, a, b),
        near(cols, b, c),
    ensures
        near(cols, a, c),
{
    assert forall|n: Text| !is_own(n) implies #[trigger] cell(a, n) == cell(c, n) by {
        assert(cell(a, n) == cell(b, n));
    }
}

/// Rows that are alike are one to every search.
proof fn lemma_near_alike(cols: Layout, a: Record, b: Record)
    requires
        row_alike(a, b),
    ensures
        near(cols, a, b),
{
    assert(is_read("$time"@) && is_read("$arrived"@));
    assert forall|n: Text| !is_own(n) implies #[trigger] cell(a, n) == cell(b, n) by {
        assert(is_read(n));
    }
}

/// The row that the module makes is the one of the meaning.
#[verifier::spinoff_prover]
proof fn lemma_moved_near(
    cols: Layout,
    old: Text,
    new: Text,
    row: Record,
    set: Seq<(Text, formal::Json)>,
)
    requires
        is_plain_row(row),
        !starred(old),
        set.len() == 1 && set[0].0 == column_of(new),
    ensures
        near(
            renamed_layout(cols, old, new),
            made_row(row, set, None, gone(cols, old), seq![one(cell(row, place_of(cols, old)))]),
            renamed_row(cols, old, new, row),
        ),
{
    hide(renamed_row);
    hide(renamed_layout);
    let place = place_of(cols, old);
    lemma_reads_itself(row, place);
    lemma_one_twice(cell(row, place));
    lemma_moved_cells(cols, old, new, row, set, one(cell(row, place)));
    lemma_renamed_cells(cols, old, new, row);
    lemma_places(cols, old, new);
    lemma_time_names();
}

/// What a field holds is what is known of it.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_known_held(
    g: Ground,
    of: super::held::Whole,
    cols: Layout,
    row: Record,
    name: Text,
)
    requires
        is_row(g, of, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        is_held(known_of(cols, name), one(cell(row, place_of(cols, name)))),
{
    let on = on_row(asks_of(g, of), cols, row);
    let place = place_of(cols, name);
    let v = one(cell(row, place));
    lemma_reads_itself(row, place);
    lemma_one_twice(cell(row, place));
    assert(meaning::read(on, place) == v);
    assert(meaning::field(on, name) == v);
    assert(as_splunk_holds(meaning::field(on, name)));
    assert(laid_out(on));
}

/// It is one that an expression may be asked of.
#[verifier::spinoff_prover]
proof fn lemma_moved_row(
    g: Ground,
    of: super::held::Whole,
    cols: Layout,
    old: Text,
    new: Text,
    row: Record,
    set: Seq<(Text, formal::Json)>,
)
    requires
        is_row(g, of, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        !starred(old),
        set.len() == 1 && set[0].0 == column_of(new),
    ensures
        is_row(
            g,
            of,
            renamed_layout(cols, old, new),
            made_row(row, set, None, gone(cols, old), seq![one(cell(row, place_of(cols, old)))]),
        ),
{
    let place = place_of(cols, old);
    let (v, column) = (one(cell(row, place)), known_of(cols, old));
    let made = made_row(row, set, None, gone(cols, old), seq![v]);
    lemma_known_held(g, of, cols, row, old);
    lemma_time_names();
    lemma_column_of(old, old);
    // Without the column first.
    let less = Layout {
        known: cols.known.remove(old),
        clock: if old == "_time"@ {
            Clock::Gone
        } else {
            cols.clock
        },
        arrival: cols.arrival && old != "_indextime"@,
        ..cols
    };
    let stay = |n: Text| n != old;
    let keep = |c: (Text, Value)| c.0 != column_of(old);
    let left = row.filter(keep);
    lemma_left_row(row, keep);
    assert(goes_with(cols, less, stay, false));
    assert(holds_after(row, left, less, stay, false)) by {
        assert forall|c: Text| #[trigger] cell(left, c) == cell(left, c) && !is_own(c) implies cell(
            left,
            c,
        ) == if stay(super::meaning::terms::name_of(c)) {
            cell(row, c)
        } else {
            Value::Missing
        } by {
            lemma_named_back(c);
            lemma_named_back(old);
        }
    }
    lemma_row_after(g, of, cols, less, stay, false, row, left);
    // And then with the new one.
    let full = with(left, column_of(new), v);
    lemma_set_row(g, of, less, left, new, column, v);
    lemma_written(left, column_of(new), v);
    assert(set_layout(less, new, column) == renamed_layout(cols, old, new));
    lemma_moved_cells(cols, old, new, row, set, v);
    assert(row_alike(made, full)) by {
        lemma_places(cols, old, new);
        assert forall|n: Text| #[trigger] is_read(n) implies cell(made, n) == cell(full, n) by {
            assert(has_one(cols, row));
        }
    }
    lemma_alike_row(g, of, renamed_layout(cols, old, new), full, made);
}

spec fn has_one(cols: Layout, row: Record) -> bool {
    super::flows::has_one_time(cols, row)
}

// ---- One item
/// The tables with one column moved, of those that are allowed.
spec fn moved_flows(may: spec_fn(Ground, Flow) -> bool, old: Text, new: Text) -> spec_fn(
    Ground,
    Flow,
) -> bool {
    |g: Ground, f: Flow| exists|was: Flow| #[trigger] may(g, was) && is_moved(old, new, was, f)
}

spec fn is_moved(old: Text, new: Text, was: Flow, f: Flow) -> bool {
    &&& f.cols == renamed_layout(was.cols, old, new)
    &&& f.rows.len() == was.rows.len()
    &&& forall|i: int|
        0 <= i < f.rows.len() ==> near(
            f.cols,
            #[trigger] f.rows[i],
            renamed_row(was.cols, old, new, was.rows[i]),
        )
}

/// A table with one column moved has the rows of the table before, each with the column moved.
#[verifier::spinoff_prover]
proof fn lemma_moved_flow(
    me: Lowering,
    from: Table,
    to: Table,
    old: Text,
    new: Text,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        !starred(old),
        exists|pin: Table, term: Term| #[trigger] moved_from(from, pin, old, new, term, to),
    ensures
        flows(me, to, moved_flows(loosely(may), old, new)),
{
    hide(renamed_row);
    hide(renamed_layout);
    hide(near);
    let (pin, term) = choose|pin: Table, term: Term| #[trigger]
        moved_from(from, pin, old, new, term, to);
    let some = loosely(may);
    let (of, cols) = (me.whole(), cols_of(from));
    assert(cols.elements == Map::<Text, Text>::empty());
    assert(flows(me, pin, some)) by {
        if pins(from, pin) {
            lemma_pinned_flow(me, from, pin, may);
        } else {
            assert forall|g: Ground, f: Flow| #[trigger]
                may(g, f) && rows_in(g, of, f) implies some(g, f) by {
                assert(flow_alike(f, f));
            }
            lemma_wider_flow(me, pin, may, some);
        }
    }
    assert(cols_of(pin) == cols);
    let (place, drop) = (place_of(cols, old), gone(cols, old));
    let set = seq![(column_of(new), term.formal())];
    let values = |g: Ground, row: Record| seq![one(cell(row, place))];
    let made = |g: Ground, row: Record| made_row(row, set, None, drop, values(g, row));
    assert forall|w: World, here: Scope, i: int|
        has_plans(w, names(me)) && is_row(ground(w), of, cols, here.row) && is_among(
            some,
            ground(w),
            cols,
            here.row,
        ) && 0 <= i < 1 implies #[trigger] worth(
        w,
        seq![term][i],
        here,
        values(ground(w), here.row)[i],
    ) by {
        lemma_reads_itself(here.row, place);
        assert(worth(w, term, here, one(column_at(Value::Map(here.row), place))));
    }
    lemma_maps_made(me, pin, to, some, seq![term], set, None, drop, values, made);
    assert forall|g: Ground, row: Record| is_given(me, pin, some, g, row) implies is_row(
        g,
        of,
        cols_of(to),
        #[trigger] made(g, row),
    ) by {
        lemma_moved_row(g, of, cols, old, new, row, set);
    }
    let more = moved_flows(some, old, new);
    assert forall|g: Ground, f: Flow| #[trigger]
        some(g, f) && f.cols == cols && is_run(me, g) && rows_in(g, of, f) implies more(
        g,
        made_flow(g, made, cols_of(to), f),
    ) by {
        let r = made_flow(g, made, cols_of(to), f);
        assert forall|i: int| 0 <= i < r.rows.len() implies near(
            r.cols,
            #[trigger] r.rows[i],
            renamed_row(f.cols, old, new, f.rows[i]),
        ) by {
            assert(is_row(g, of, cols, f.rows[i]));
            assert(r.rows[i] == made(g, f.rows[i]));
            lemma_moved_near(cols, old, new, f.rows[i], set);
        }
        assert(is_moved(old, new, f, r));
    }
    if let Running::By(keys) = pin.order {
        assert forall|g: Ground, row: Record, k: int, n: Text|
            is_given(me, pin, some, g, row) && 0 <= k < keys@.len() && names_field(
                (#[trigger] keys@[k]).0.formal(),
                n,
            ) implies column_at(Value::Map(#[trigger] made(g, row)), n) == #[trigger] column_at(
            Value::Map(row),
            n,
        ) by {
            lemma_column_of(old, new);
            lemma_column_of(new, new);
            assert(n != column_of(old) && n != column_of(new)) by {
                if pins(from, pin) {
                    lemma_pinned_keys(from, pin);
                } else {
                    let lost = seq![column_of(old), column_of(new)];
                    assert(runs_by_none(pin.order, lost));
                    assert(!names_field(keys@[k].0.formal(), lost[0]));
                    assert(!names_field(keys@[k].0.formal(), lost[1]));
                }
            }
            lemma_reads_itself(row, place);
            lemma_one_twice(cell(row, place));
            lemma_moved_cells(cols, old, new, row, set, one(cell(row, place)));
            lemma_reads_itself(row, n);
            lemma_reads_itself(made(g, row), n);
        }
    }
    lemma_mapped_flow(me, pin, to, made, some, more);
}

// ---- The walk over the items
/// What holds after the first `n` items of a `rename` that was asked of `from`.
#[verifier::opaque]
spec fn renamed_so_far(
    was: Lowering,
    from: Table,
    me: Lowering,
    table: Table,
    items: Seq<(Text, Text)>,
    n: nat,
) -> bool {
    &&& goes_on(me, was)
    &&& carries(was, from, me, table)
    &&& runs_like(from.order, table.order)
    &&& cols_of(table) == rename_layout(cols_of(from), items, n)
    &&& cut_free(me, was) ==> forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
        flows(was, from, may) ==> flows(me, table, so_far(items, n, only_with(cols_of(from), may)))
}

/// The tables that are allowed, with the columns that the stage is asked of.
spec fn only_with(cols: Layout, may: spec_fn(Ground, Flow) -> bool) -> spec_fn(
    Ground,
    Flow,
) -> bool {
    |g: Ground, f: Flow| may(g, f) && f.cols == cols
}

/// It holds before the first.
proof fn lemma_renamed_none(me: Lowering, table: Table, items: Seq<(Text, Text)>)
    ensures
        renamed_so_far(me, table, me, table, items, 0),
{
    reveal(renamed_so_far);
    lemma_goes_on_itself(me);
    let cols = cols_of(table);
    assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
        flows(me, table, may) implies flows(me, table, so_far(items, 0, only_with(cols, may))) by {
        let some = only_with(cols, may);
        let more = so_far(items, 0, some);
        assert forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols && rows_in(g, me.whole(), f) implies more(g, f) by {
            assert(some(g, f));
            assert(after_some(items, 0, f, f));
        }
        lemma_wider_flow(me, table, may, more);
    }
}

/// An item whose old name comes again later changes nothing.
proof fn lemma_renamed_same(
    was: Lowering,
    from: Table,
    me: Lowering,
    table: Table,
    items: Seq<(Text, Text)>,
    n: nat,
)
    requires
        renamed_so_far(was, from, me, table, items, n),
        n < items.len(),
        renamed_again(items, n as int),
    ensures
        renamed_so_far(was, from, me, table, items, n + 1),
{
    reveal(renamed_so_far);
    let cols = cols_of(from);
    assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
        flows(was, from, may) && cut_free(me, was) implies flows(
        me,
        table,
        so_far(items, n + 1, only_with(cols, may)),
    ) by {
        let some = only_with(cols, may);
        let (less, more) = (so_far(items, n, some), so_far(items, n + 1, some));
        assert forall|g: Ground, f: Flow| #[trigger] less(g, f) implies more(g, f) by {
            let before = choose|before: Flow| #[trigger]
                some(g, before) && after_some(items, n, before, f);
            assert(after_some(items, n + 1, before, f));
        }
        lemma_wider_flow(me, table, less, more);
    }
}

/// One item more: `bare` is the table with its column moved, and `to` that whose plan may have
/// got a name.
#[verifier::spinoff_prover]
proof fn lemma_renamed_more(
    was: Lowering,
    from: Table,
    me: Lowering,
    table: Table,
    bare: Table,
    after: Lowering,
    to: Table,
    items: Seq<(Text, Text)>,
    n: nat,
)
    requires
        renamed_so_far(was, from, me, table, items, n),
        n < items.len(),
        whole_items(items),
        !renamed_again(items, n as int),
        exists|pin: Table, term: Term| #[trigger]
            moved_from(table, pin, items[n as int].0, items[n as int].1, term, bare),
        after == (Lowering { session: after.session, ..me }),
        to == (Table { plan: to.plan, ..bare }),
        to.plan == bare.plan && after.session.named() == me.session.named() || exists|name: Text|
            !crate::session::is_named(me.session.named(), name) && name != "main"@
                && after.session.named() == me.session.named().push((name, bare.plan.formal()))
                && #[trigger] crate::session::refers(to.plan.formal(), name),
        after.session.speaks() == me.session.speaks(),
        after.session.alone() == me.session.alone(),
        after.session.large() == me.session.large(),
        after.session.cuts() == me.session.cuts(),
    ensures
        renamed_so_far(was, from, after, to, items, n + 1),
{
    hide(renamed_layout);
    hide(moved_from);
    reveal(renamed_so_far);
    lemma_eased(me, bare, after, to);
    lemma_goes_on_after(after, me, was);
    let (old, new) = items[n as int];
    let cols = cols_of(from);
    assert(cols_of(bare) == renamed_layout(cols_of(table), old, new) && runs_like(
        table.order,
        bare.order,
    )) by {
        reveal(moved_from);
    }
    assert(carries(was, from, after, to)) by {
        reveal(moved_from);
        let (pin, term) = choose|pin: Table, term: Term| #[trigger]
            moved_from(table, pin, old, new, term, bare);
        lemma_goes_on_itself(me);
        lemma_carries_through(me, table, pin, me, bare);
        lemma_carries_eased(me, bare, after, to);
    }
    assert(cols_of(to) == rename_layout(cols, items, n + 1));
    if cut_free(after, was) {
        assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(was, from, may) implies flows(
            after,
            to,
            so_far(items, n + 1, only_with(cols, may)),
        ) by {
            let some = only_with(cols, may);
            let less = so_far(items, n, some);
            assert(flows(me, table, less));
            lemma_moved_flow(me, table, bare, old, new, less);
            let (mid, more) = (moved_flows(loosely(less), old, new), so_far(items, n + 1, some));
            assert forall|g: Ground, f: Flow| #[trigger] mid(g, f) implies more(g, f) by {
                lemma_moved_more(cols, items, n, may, g, f);
            }
            lemma_wider_flow(me, bare, mid, more);
        }
    }
}

/// The rows after one item more are those that the meaning gives.
#[verifier::spinoff_prover]
proof fn lemma_moved_more(
    cols: Layout,
    items: Seq<(Text, Text)>,
    n: nat,
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    f: Flow,
)
    requires
        n < items.len(),
        !starred(items[n as int].0),
        !renamed_again(items, n as int),
        moved_flows(
            loosely(so_far(items, n, only_with(cols, may))),
            items[n as int].0,
            items[n as int].1,
        )(g, f),
    ensures
        so_far(items, n + 1, only_with(cols, may))(g, f),
{
    hide(renamed_row);
    hide(renamed_layout);
    hide(near);
    hide(row_alike);
    let (old, new) = items[n as int];
    let some = only_with(cols, may);
    let less = so_far(items, n, some);
    let close = choose|close: Flow| #[trigger]
        loosely(less)(g, close) && is_moved(old, new, close, f);
    let was = choose|was: Flow| #[trigger] less(g, was) && flow_alike(close, was);
    let before = choose|before: Flow| #[trigger]
        some(g, before) && after_some(items, n, before, was);
    let now = rename_layout(cols, items, n);
    assert forall|i: int| 0 <= i < f.rows.len() implies near(
        f.cols,
        #[trigger] f.rows[i],
        rename_row(before.cols, items, n + 1, before.rows[i]),
    ) by {
        let (x, y, z) = (close.rows[i], was.rows[i], rename_row(cols, items, n, before.rows[i]));
        assert(row_alike(x, y));
        assert(near(now, y, z));
        lemma_near_alike(now, x, y);
        lemma_near_on(now, x, y, z);
        lemma_near_moved(now, old, new, x, z);
        lemma_near_on(
            f.cols,
            f.rows[i],
            renamed_row(now, old, new, x),
            renamed_row(now, old, new, z),
        );
    }
    assert(after_some(items, n + 1, before, f));
}

/// After the last one the stage has done what it promises.
#[verifier::spinoff_prover]
proof fn lemma_rename(
    was: Lowering,
    from: Table,
    me: Lowering,
    to: Table,
    of: Stage,
    first: bool,
    items: Seq<(Text, Text)>,
)
    requires
        renamed_so_far(was, from, me, to, items, items.len()),
        whole_items(items),
        of.does matches Does::Rename(Some(all)) && rename_items(all@) == items,
    ensures
        stage_said(was, from, me, to, of, first),
{
    hide(rename_row);
    hide(rename_layout);
    hide(near);
    reveal(renamed_so_far);
    let (whole, cols) = (was.whole(), cols_of(from));
    if cut_free(me, was) {
        assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(was, from, may) implies flows(me, to, given(whole, of, first, may)) by {
            let some = only_with(cols, may);
            let (less, more) = (so_far(items, items.len(), some), given(whole, of, first, may));
            assert forall|g: Ground, f: Flow| #[trigger] less(g, f) implies more(g, f) by {
                let before = choose|before: Flow| #[trigger]
                    some(g, before) && after_some(items, items.len(), before, f);
                lemma_rename_command(asks_of(g, whole), of, first, items, before, f);
                assert(may(g, before));
            }
            lemma_wider_flow(me, to, less, more);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_rename_command(
    s: Searched,
    of: Stage,
    first: bool,
    items: Seq<(Text, Text)>,
    before: Flow,
    f: Flow,
)
    requires
        whole_items(items),
        of.does matches Does::Rename(Some(all)) && rename_items(all@) == items,
        after_some(items, items.len(), before, f),
    ensures
        command(s, of, first, before, f),
{
    hide(rename_row);
    hide(rename_layout);
    hide(same_row);
    assert(renames_said(before.cols, items)) by {
        assert forall|i: int| 0 <= i < items.len() implies rename_said(
            rename_layout(before.cols, items, i as nat),
            (#[trigger] items[i]).0,
            items[i].1,
        ) by {
            lemma_no_star(items[i].0);
            lemma_no_star(items[i].1);
        }
    }
    let each = |row: Record| rename_row(before.cols, items, items.len(), row);
    let meant = before.rows.map_values(each);
    assert(same_rows(f.cols, f.rows, meant)) by {
        assert forall|i: int| 0 <= i < f.rows.len() implies same_row(
            f.cols,
            #[trigger] f.rows[i],
            meant[i],
        ) by {
            assert(meant[i] == rename_row(before.cols, items, items.len(), before.rows[i]));
            assert(near(f.cols, f.rows[i], meant[i]));
            lemma_same_row(f.cols, f.rows[i], meant[i]);
        }
    }
}

/// A name without a `*` has at most one.
proof fn lemma_no_star(t: Text)
    requires
        !starred(t),
    ensures
        one_star(t),
{
    lemma_none_found(t, 0);
}

/// None is found where there is none.
proof fn lemma_none_found(t: Text, from: nat)
    requires
        !starred(t),
    ensures
        find(t, "*"@, from) is None,
    decreases t.len() + 1 - from,
{
    reveal_strlit("*");
    if from <= t.len() {
        let rest = t.skip(from as int);
        if starts(rest, "*"@) {
            assert(rest.take(1)[0] == '*');
            assert(t[from as int] == '*');
        }
        lemma_none_found(t, from + 1);
    }
}

} // verus!
