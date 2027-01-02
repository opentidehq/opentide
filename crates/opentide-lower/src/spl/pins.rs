//! A column that a stage writes, beside those that the rows run by.
//!
//! What is proved: rows stay in their order when a column that puts them there is written over,
//! for its values are kept under names of the module's own ([`pinned`]); and a table with one
//! column written ([`put`]) has the rows that `rows::put` gives of the rows before, but for what
//! no expression reads ([`row_alike`]).
use opentide_core::duration::decimal_of;
#[cfg(verus_keep_ghost)]
use opentide_core::duration::{decimal_text, digit_char};
use opentide_mir::Kind as Is;
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table as Tuples};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Record, Text, Value, column as column_at, one, own as is_own, with,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::cells::{
    cell, is_plain_row, lemma_column_of, lemma_put, lemma_reads_itself, lemma_time_names,
    lemma_written,
};
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::expression::as_splunk_holds;
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_told, asks_of, cols_of, flows, is_among, is_given, is_row, is_run, keys_known,
    lemma_mapped_by, lemma_mapped_flow, lemma_wider_flow, made_flow, names, names_field,
    order_known, rows_in, ways,
};
#[cfg(verus_keep_ghost)]
use super::held::{Whole, is_flat, laid_out};
#[cfg(verus_keep_ghost)]
use super::mapped::{
    lemma_all_stay, lemma_made_row, lemma_maps, lemma_maps_made, made_row, maps, no_names, sets,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows as lines;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Layout, can_hold, column_of, is_arrival};
#[cfg(verus_keep_ghost)]
use super::names::lemma_one_text;
#[cfg(verus_keep_ghost)]
use super::table::reads;
use super::table::{Column, Running, Table, own};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Json, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_json, members_of};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::worth;

verus! {

// ---- Names of the module's own
/// The name of the column that keeps the key at a place of an order.
pub open spec fn order_name(at: int) -> Text {
    "$order"@ + decimal_text(at as nat)
}

/// Two numbers that are written alike are one.
pub(in crate::spl) proof fn lemma_decimal_once(a: nat, b: nat)
    requires
        decimal_text(a) == decimal_text(b),
    ensures
        a == b,
    decreases a,
{
    let (x, y) = (decimal_text(a), decimal_text(b));
    reveal_with_fuel(decimal_text, 2);
    assert(x.last() == digit_char((a % 10) as u8));
    assert(y.last() == digit_char((b % 10) as u8));
    assert(a % 10 == b % 10);
    if a >= 10 && b >= 10 {
        assert(x.drop_last() =~= decimal_text(a / 10));
        assert(y.drop_last() =~= decimal_text(b / 10));
        lemma_decimal_once(a / 10, b / 10);
    } else {
        if a >= 10 {
            assert(decimal_text(a / 10).len() > 0);
        }
        if b >= 10 {
            assert(decimal_text(b / 10).len() > 0);
        }
    }
}

/// Such a name is the module's own, none that a search reads, and each place has its own.
pub(in crate::spl) proof fn lemma_order_name(a: int, b: int)
    requires
        0 <= a,
        0 <= b,
    ensures
        is_own(order_name(a)),
        order_name(a) != "$time"@,
        order_name(a) != "$arrived"@,
        order_name(a) == order_name(b) ==> a == b,
{
    reveal_strlit("$order");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    let (x, y) = (order_name(a), order_name(b));
    assert(x[0] == '$' && x[1] == 'o');
    if x == y {
        assert(decimal_text(a as nat) =~= x.skip(6));
        assert(decimal_text(b as nat) =~= y.skip(6));
        lemma_decimal_once(a as nat, b as nat);
    }
}

// ---- Rows that a search cannot tell apart
/// Whether a search may read a column of this name.
pub open spec fn is_read(name: Text) -> bool {
    !is_own(name) || name == "$time"@ || name == "$arrived"@
}

/// Whether two rows hold the same in every column that a search may read. A column that was set
/// to nothing is one that is not there.
pub open spec fn row_alike(a: Record, b: Record) -> bool {
    &&& is_plain_row(a)
    &&& is_plain_row(b)
    &&& forall|name: Text| #[trigger] is_read(name) ==> cell(a, name) == cell(b, name)
}

/// The same of the rows of two tables, one by one.
pub(in crate::spl) open spec fn flow_alike(a: Flow, b: Flow) -> bool {
    &&& a.cols == b.cols
    &&& a.rows.len() == b.rows.len()
    &&& forall|i: int| 0 <= i < a.rows.len() ==> row_alike(#[trigger] a.rows[i], b.rows[i])
}

/// The tables that are alike one that is allowed.
pub(in crate::spl) open spec fn loosely(may: spec_fn(Ground, Flow) -> bool) -> spec_fn(
    Ground,
    Flow,
) -> bool {
    |g: Ground, f: Flow| exists|was: Flow| #[trigger] may(g, was) && flow_alike(f, was)
}

/// A row like one that an expression may be asked of is one too, where nothing in it is a map or
/// a list of lists.
pub(in crate::spl) proof fn lemma_alike_row(
    g: Ground,
    of: Whole,
    cols: Layout,
    a: Record,
    b: Record,
)
    requires
        is_row(g, of, cols, a),
        row_alike(b, a),
    ensures
        is_row(g, of, cols, b),
{
    let (x, y) = (on_row(asks_of(g, of), cols, a), on_row(asks_of(g, of), cols, b));
    assert forall|name: Text| #[trigger]
        meaning::read(y, name) == one(cell(b, name)) && is_flat(meaning::read(y, name)) by {
        lemma_reads_itself(b, name);
    }
    assert forall|name: Text| is_read(name) implies #[trigger] meaning::read(y, name)
        == meaning::read(x, name) by {
        lemma_reads_itself(a, name);
    }
    lemma_places_read(cols);
    lemma_time_names();
    assert(is_read("_time"@) && is_read("_indextime"@));
    assert forall|name: Text| #[trigger] meaning::field(y, name) == meaning::field(x, name) by {
        assert(is_read(meaning::place_of(cols, name)));
    }
    assert(laid_out(y)) by {
        assert forall|name: Text| #[trigger] is_read(column_of(name)) by {
            lemma_column_of(name, name);
        }
    }
}

/// Every place where a field may stand is one that a search may read.
pub(in crate::spl) proof fn lemma_places_read(cols: Layout)
    ensures
        forall|name: Text| is_read(#[trigger] meaning::place_of(cols, name)),
        forall|name: Text| is_read(#[trigger] column_of(name)),
        is_read("$time"@),
        is_read("$arrived"@),
{
    assert forall|name: Text| is_read(#[trigger] column_of(name)) by {
        lemma_column_of(name, name);
    }
}

// ---- The keys of an order
/// Whether the keys of one table are columns of another, which holds them under names of the
/// module's own beside what the row had.
pub(in crate::spl) open spec fn pins(from: Table, to: Table) -> bool {
    match (from.order, to.order) {
        (Running::By(keys), Running::By(held)) => {
            &&& to.columns == from.columns
            &&& to.closed == from.closed
            &&& to.clock == from.clock
            &&& to.arrival == from.arrival
            &&& held@.len() == keys@.len()
            &&& forall|k: int|
                0 <= k < keys@.len() ==> {
                    &&& (#[trigger] held@[k]).1 == keys@[k].1
                    &&& reads(held@[k].0, order_name(k))
                    &&& held@[k].0.formal() == field_json(order_name(k))
                }
            &&& maps(
                to.plan.formal(),
                from.plan.formal(),
                Seq::new(keys@.len(), |k: int| (order_name(k), keys@[k].0.formal())),
                None,
                no_names(),
            )
        },
        _ => false,
    }
}

/// Whether no key of an order names one of these columns.
pub(in crate::spl) open spec fn runs_by_none(order: Running, lost: Seq<Text>) -> bool {
    order matches Running::By(keys) ==> forall|k: int, i: int|
        0 <= k < keys@.len() && 0 <= i < lost.len() ==> !names_field(
            (#[trigger] keys@[k]).0.formal(),
            #[trigger] lost[i],
        )
}

/// The term that reads a column.
pub open spec fn field_json(name: Text) -> formal::Json {
    formal::Json::Object(seq![("field"@, formal::Json::Str(name))])
}

/// Whether a member of an object names a column.
spec fn member_names(one: (Text, formal::Json), name: Text) -> bool {
    one.0 == "field"@ && one.1 == formal::Json::Str(name) || names_field(one.1, name)
}

/// What stands in an object is smaller than it.
proof fn lemma_member_smaller(j: formal::Json, i: int)
    requires
        j matches formal::Json::Object(all) && 0 <= i < all.len(),
    ensures
        is_smaller_than(j->Object_0[i].1, j),
{
    let one = j->Object_0[i];
}

/// The keys that a table is given are columns of the module's own that no search reads.
pub(in crate::spl) proof fn lemma_pinned_keys(from: Table, to: Table)
    requires
        pins(from, to),
    ensures
        to.order matches Running::By(held) && forall|k: int, n: Text|
            #![trigger names_field(held@[k].0.formal(), n)]
            0 <= k < held@.len() && names_field(held@[k].0.formal(), n) ==> is_own(n) && !is_read(
                n,
            ),
{
    if let Running::By(held) = to.order {
        assert forall|k: int, n: Text|
            #![trigger names_field(held@[k].0.formal(), n)]
            0 <= k < held@.len() && names_field(held@[k].0.formal(), n) implies is_own(n)
            && !is_read(n) by {
            assert(held@[k].0.formal() == field_json(order_name(k)));
            lemma_field_json(order_name(k));
            lemma_order_name(k, k);
        }
    }
}

/// It names that column alone.
pub(in crate::spl) proof fn lemma_field_json(name: Text)
    ensures
        forall|n: Text| #[trigger] names_field(field_json(name), n) <==> n == name,
{
    let of = seq![("field"@, formal::Json::Str(name))];
    assert forall|n: Text| #[trigger] names_field(field_json(name), n) <==> n == name by {
        reveal_with_fuel(names_field, 2);
        assert(of[0] == ("field"@, formal::Json::Str(name)));
        if n == name {
            assert(field_json(name)->Object_0[0].0 == "field"@);
        }
    }
}

} // verus!

/// Whether a term names a column of the row.
#[verus_spec(r =>
    ensures
        r == names_field(json(*of), name@),
    decreases json(*of),
)]
fn names_it_in(of: &Json, name: &str) -> bool {
    proof! { lemma_json(*of); }
    match &of.kind {
        Is::List(items) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    json(*of) == crate::made::listed(items@),
                    i <= items@.len(),
                    forall|k: int| 0 <= k < i ==> !names_field(#[trigger] json(*of)->List_0[k], name@),
                decreases items@.len() - i,
            ))]
            while i < items.len() {
                proof! { assert(json(*of)->List_0[i as int] == json(items@[i as int])); }
                if names_it_in(&items[i], name) {
                    return true;
                }
                i += 1;
            }
            false
        }
        Is::Object(members) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    json(*of) == formal::Json::Object(members_of(members@)),
                    i <= members@.len(),
                    forall|k: int| 0 <= k < i ==> {
                        let one = #[trigger] json(*of)->Object_0[k];
                        !(one.0 == "field"@ && one.1 == formal::Json::Str(name@)) && !names_field(one.1, name@)
                    },
                decreases members@.len() - i,
            ))]
            while i < members.len() {
                let (key, value) = &members[i];
                proof! {
                    assert(json(*of)->Object_0[i as int] == (key@, json(*value)));
                    lemma_json(*value);
                }
                #[cfg_attr(
                    not(verus_keep_ghost),
                    expect(clippy::collapsible_if, reason = "Verus does not read let chains")
                )]
                if let Is::Str(field) = &value.kind {
                    if key.as_str() == "field" && field.as_str() == name {
                        return true;
                    }
                }
                if names_it_in(value, name) {
                    return true;
                }
                i += 1;
            }
            false
        }
        _ => false,
    }
}

/// Puts the columns that a term names among some names.
#[verus_spec(
    ensures
        forall|c: Text| #[trigger] texts_of(final(into)@).contains(c) <==> texts_of(old(into)@).contains(c) || names_field(json(*of), c),
    decreases json(*of),
)]
fn put_names(of: &Json, into: &mut Vec<String>) {
    proof! { lemma_json(*of); }
    proof_decl! { let ghost was = into@; }
    match &of.kind {
        Is::List(items) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    json(*of) == crate::made::listed(items@),
                    i <= items@.len(),
                    forall|c: Text| #[trigger] texts_of(into@).contains(c) <==> texts_of(was).contains(c) || exists|k: int|
                        0 <= k < i && names_field(#[trigger] json(*of)->List_0[k], c),
                decreases items@.len() - i,
            ))]
            while i < items.len() {
                proof! { assert(json(*of)->List_0[i as int] == json(items@[i as int])); }
                proof_decl! { let ghost before = into@; }
                put_names(&items[i], into);
                proof! {
                    assert forall|c: Text| #[trigger] texts_of(into@).contains(c) <==> texts_of(was).contains(c) || exists|k: int|
                        0 <= k < i + 1 && names_field(#[trigger] json(*of)->List_0[k], c) by {
                        assert(texts_of(into@).contains(c) <==> texts_of(before).contains(c) || names_field(json(*of)->List_0[i as int], c));
                    }
                }
                i += 1;
            }
        }
        Is::Object(members) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    json(*of) == formal::Json::Object(members_of(members@)),
                    i <= members@.len(),
                    forall|c: Text| #[trigger] texts_of(into@).contains(c) <==> texts_of(was).contains(c) || exists|k: int|
                        0 <= k < i && member_names(#[trigger] json(*of)->Object_0[k], c),
                decreases members@.len() - i,
            ))]
            while i < members.len() {
                let (key, value) = &members[i];
                proof! {
                    assert(json(*of)->Object_0[i as int] == (key@, json(*value)));
                    lemma_json(*value);
                }
                proof! {
                    lemma_member_smaller(json(*of), i as int);
                }
                proof_decl! { let ghost before = into@; }
                if let Is::Str(field) = &value.kind {
                    if key.as_str() == "field" {
                        into.push(field.clone());
                    }
                } else {
                    put_names(value, into);
                }
                proof! {
                    lemma_one_text(before, into@);
                    let one = json(*of)->Object_0[i as int];
                    assert forall|c: Text| #[trigger] texts_of(into@).contains(c) <==> texts_of(was).contains(c) || exists|k: int|
                        0 <= k < i + 1 && member_names(#[trigger] json(*of)->Object_0[k], c) by {
                        assert(texts_of(into@).contains(c) <==> texts_of(before).contains(c) || member_names(one, c));
                    }
                }
                i += 1;
            }
        }
        _ => {}
    }
}

/// The columns that the keys of an order name.
#[verus_spec(r =>
    ensures
        forall|c: Text| #[trigger] texts_of(r@).contains(c) <==> (order matches Running::By(keys) && exists|k: int|
            0 <= k < keys@.len() && names_field((#[trigger] keys@[k]).0.formal(), c)),
)]
pub(super) fn key_names(order: &Running) -> Vec<String> {
    let mut r: Vec<String> = Vec::new();
    let Running::By(keys) = order else {
        return r;
    };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            forall|c: Text| #[trigger] texts_of(r@).contains(c) <==> exists|k: int|
                0 <= k < i && names_field((#[trigger] keys@[k]).0.formal(), c),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        proof_decl! { let ghost before = r@; }
        put_names(keys[i].0.draft(), &mut r);
        proof! {
            assert forall|c: Text| #[trigger] texts_of(r@).contains(c) <==> exists|k: int|
                0 <= k < i + 1 && names_field((#[trigger] keys@[k]).0.formal(), c) by {
                assert(texts_of(r@).contains(c) <==> texts_of(before).contains(c) || names_field(keys@[i as int].0.formal(), c));
            }
        }
        i += 1;
    }
    r
}

/// Whether an order reads one of these columns.
#[verus_spec(r =>
    ensures
        r || forall|k: int, i: int| 0 <= k < keys@.len() && 0 <= i < lost@.len() ==> !names_field(
            (#[trigger] keys@[k]).0.formal(),
            (#[trigger] lost@[i])@,
        ),
)]
fn reads_one(keys: &[(Term, bool)], lost: &[String]) -> bool {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= keys@.len(),
            forall|q: int, i: int| 0 <= q < k && 0 <= i < lost@.len() ==> !names_field(
                (#[trigger] keys@[q]).0.formal(),
                (#[trigger] lost@[i])@,
            ),
        decreases keys@.len() - k,
    ))]
    while k < keys.len() {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k < keys@.len(),
                i <= lost@.len(),
                forall|q: int| 0 <= q < i ==> !names_field(
                    keys@[k as int].0.formal(),
                    (#[trigger] lost@[q])@,
                ),
            decreases lost@.len() - i,
        ))]
        while i < lost.len() {
            if names_it_in(keys[k].0.draft(), lost[i].as_str()) {
                return true;
            }
            i += 1;
        }
        k += 1;
    }
    false
}

/// The name of the column that keeps the key at a place.
#[verus_spec(r => ensures r@ == order_name(at as int))]
fn order_column(at: usize) -> String {
    let mut name = "$order".to_owned();
    name.push_str(&decimal_of(at as u64));
    name
}

/// Rows that stay where they are when these columns, which may put them there, change: their keys
/// become columns of the module's own.
#[verus_spec(r =>
    ensures
        pins(table, r) || r == table && runs_by_none(table.order, crate::spl::columns::texts_of(lost@)),
)]
pub(super) fn pinned(table: Table, lost: &[String]) -> Table {
    let Running::By(keys) = &table.order else {
        return table;
    };
    if !reads_one(keys.as_slice(), lost) {
        return table;
    }
    pin_all(table)
}

/// The same whatever columns change.
#[verus_spec(r =>
    ensures
        table.order is By ==> pins(table, r),
        !(table.order is By) ==> r == table,
)]
pub(super) fn pin_all(table: Table) -> Table {
    let Running::By(keys) = &table.order else {
        return table;
    };
    let mut set: Vec<(String, Term)> = Vec::new();
    let mut held: Vec<(Term, bool)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            set@.len() == i,
            held@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] set@[k]).0@ == order_name(k) && set@[k].1.formal()
                == keys@[k].0.formal(),
            forall|k: int| 0 <= k < i ==> {
                &&& (#[trigger] held@[k]).1 == keys@[k].1
                &&& reads(held@[k].0, order_name(k))
                &&& held@[k].0.formal() == field_json(order_name(k))
            },
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        let name = order_column(i);
        let read = super::table::read_column(&name);
        set.push((name, keys[i].0.again()));
        held.push((read, keys[i].1));
        i += 1;
    }
    proof_decl! { let ghost (made, were) = (set@, keys@); }
    let plan = table.plan.map(set);
    let r = Table {
        plan,
        columns: table.columns,
        closed: table.closed,
        clock: table.clock,
        arrival: table.arrival,
        order: Running::By(held),
        listed: table.listed,
    };
    proof! {
        lemma_maps(r.plan.formal(), table.plan.formal(), made);
        assert(sets(made) =~= Seq::new(were.len(), |k: int| (order_name(k), were[k].0.formal())));
    }
    r
}

verus! {

/// What is said of a table with one column written: the plan of `pin`, which is the table or the
/// table with its keys kept, with the column set to the term.
pub(in crate::spl) open spec fn put_from(
    table: Table,
    pin: Table,
    name: Text,
    term: Term,
    column: Column,
    r: Table,
) -> bool {
    &&& pins(table, pin) || pin == table && runs_by_none(table.order, seq![column_of(name)])
    &&& cols_of(r) == set_layout(cols_of(table), name, column)
    &&& r.order == pin.order
    &&& maps(
        r.plan.formal(),
        pin.plan.formal(),
        seq![(column_of(name), term.formal())],
        None,
        no_names(),
    )
}

/// The columns after one is set (`Table::set`).
pub open spec fn set_layout(cols: Layout, name: Text, column: Column) -> Layout {
    Layout {
        known: cols.known.insert(name, column),
        clock: if name == "_time"@ {
            super::table::Clock::Column
        } else {
            cols.clock
        },
        arrival: cols.arrival && name != "_indextime"@,
        ..cols
    }
}

} // verus!

/// One new column.
#[verus_spec(r =>
    ensures
        exists|pin: Table| #[trigger] put_from(table, pin, name@, term, column, r),
)]
pub(super) fn put(table: Table, name: &str, term: Term, column: Column) -> Table {
    proof_decl! { let ghost (was, says) = (table, term); }
    let lost = vec![own(name)];
    let mut table = pinned(table, lost.as_slice());
    proof_decl! { let ghost pin = table; }
    table.set(name, column);
    let set = vec![(own(name), term)];
    proof_decl! { let ghost made = set@; }
    let r = Table {
        plan: table.plan.map(set),
        columns: table.columns,
        closed: table.closed,
        clock: table.clock,
        arrival: table.arrival,
        order: table.order,
        listed: table.listed,
    };
    proof! {
        assert(super::columns::texts_of(lost@) =~= seq![column_of(name@)]);
        lemma_maps(r.plan.formal(), pin.plan.formal(), made);
        assert(sets(made) =~= seq![(column_of(name@), says.formal())]);
        assert(cols_of(r) == set_layout(cols_of(was), name@, column));
        assert(put_from(was, pin, name@, says, column, r));
    }
    r
}

verus! {

// ---- What a table with its keys kept says
/// The rows of a table with its keys kept are those of the table, but for what no search reads.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_pinned_flow(
    me: Lowering,
    from: Table,
    to: Table,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        pins(from, to),
    ensures
        flows(me, to, loosely(may)),
{
    reveal(flows);
    let (of, cols, all) = (me.whole(), cols_of(from), names(me));
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(all, from.order, values) && table_of(
            from.plan.formal(),
            all,
            as_told(of, cols, from.order, values, may),
        );
    if let (Running::By(keys), Running::By(held)) = (from.order, to.order) {
        let set = Seq::new(keys@.len(), |k: int| (order_name(k), keys@[k].0.formal()));
        let terms = Seq::new(keys@.len(), |k: int| keys@[k].0);
        let made = |g: Ground, row: Record| made_row(row, set, None, no_names(), values(g, row));
        let new = |g: Ground, row: Record|
            Seq::new(keys@.len(), |k: int| one(cell(row, order_name(k))));
        assert(cols_of(to) == cols);
        assert forall|g: Ground, row: Record| is_plain_row(row) implies row_alike(
            #[trigger] made(g, row),
            row,
        ) && new(g, made(g, row)) == values(g, row) by {
            lemma_pinned_row(row, set, values(g, row), keys@.len());
            assert(new(g, made(g, row)) =~= values(g, row));
        }
        assert(keys_known(all, held@, new)) by {
            let at = Seq::new(held@.len(), |k: int| order_name(k));
            assert forall|g: Ground, row: Record| #[trigger]
                new(g, row) == Seq::new(held@.len(), |k: int| one(cell(row, at[k]))) by {
                assert(new(g, row) =~= Seq::new(held@.len(), |k: int| one(cell(row, at[k]))));
            }
            lemma_held_keys(all, held@, at, new);
        }
        assert(ways(held@) =~= ways(keys@));
        lemma_maps_made(me, from, to, may, terms, set, None, no_names(), values, made);
        assert forall|g: Ground, row: Record| is_given(me, from, may, g, row) implies is_row(
            g,
            of,
            cols_of(to),
            #[trigger] made(g, row),
        ) && new(g, made(g, row)) == values(g, row) by {
            lemma_alike_row(g, of, cols, row, made(g, row));
        }
        let more = loosely(may);
        assert forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols && rows_in(g, of, f) implies more(
            g,
            made_flow(g, made, cols_of(to), f),
        ) by {
            let r = made_flow(g, made, cols_of(to), f);
            assert forall|i: int| 0 <= i < r.rows.len() implies row_alike(
                #[trigger] r.rows[i],
                f.rows[i],
            ) by {
                assert(is_row(g, of, cols, f.rows[i]));
                assert(r.rows[i] == made(g, f.rows[i]));
            }
            assert(flow_alike(r, f));
        }
        lemma_mapped_by(me, from, to, made, may, more, values, new);
    }
}

/// Keys that are columns are known of each row.
pub(in crate::spl) proof fn lemma_held_keys(
    all: crate::told::plans::Names,
    held: Seq<(Term, bool)>,
    at: Seq<Text>,
    new: spec_fn(Ground, Record) -> Seq<Value>,
)
    requires
        at.len() == held.len(),
        forall|k: int|
            0 <= k < held.len() ==> reads((#[trigger] held[k]).0, at[k]) && held[k].0.formal()
                == field_json(at[k]),
        forall|g: Ground, row: Record| #[trigger]
            new(g, row) == Seq::new(held.len(), |k: int| one(cell(row, at[k]))),
    ensures
        keys_known(all, held, new),
{
    assert forall|w: World, here: Scope, k: int|
        has_plans(w, all) && is_plain_row(here.row) && 0 <= k < held.len() implies #[trigger] worth(
        w,
        held[k].0,
        here,
        new(ground(w), here.row)[k],
    ) by {
        lemma_reads_itself(here.row, at[k]);
        assert(reads(held[k].0, at[k]));
        assert(worth(w, held[k].0, here, one(column_at(Value::Map(here.row), at[k]))));
    }
    assert forall|g: Ground, row: Record, k: int|
        is_plain_row(row) && 0 <= k < held.len() implies is_flat(#[trigger] new(g, row)[k]) && one(
        new(g, row)[k],
    ) == new(g, row)[k] by {
        lemma_reads_itself(row, at[k]);
        super::cells::lemma_one_twice(cell(row, at[k]));
    }
    assert forall|g: Ground, a: Record, b: Record, k: int|
        #![trigger new(g, a)[k], new(g, b)[k]]
        is_plain_row(a) && is_plain_row(b) && 0 <= k < held.len() && (forall|name: Text|
            names_field(held[k].0.formal(), name) ==> #[trigger] column_at(Value::Map(a), name)
                == column_at(Value::Map(b), name)) implies new(g, a)[k] == new(g, b)[k] by {
        lemma_reads_itself(a, at[k]);
        lemma_reads_itself(b, at[k]);
        assert(held[k].0.formal() == field_json(at[k]));
        lemma_field_json(at[k]);
        assert(column_at(Value::Map(a), at[k]) == column_at(Value::Map(b), at[k]));
    }
}

/// A row with its keys beside what it had.
proof fn lemma_pinned_row(row: Record, set: Seq<(Text, formal::Json)>, values: Seq<Value>, n: nat)
    requires
        is_plain_row(row),
        set.len() == n,
        values.len() == n,
        forall|k: int| 0 <= k < n ==> (#[trigger] set[k]).0 == order_name(k),
        forall|k: int| 0 <= k < n ==> is_flat(#[trigger] values[k]) && one(values[k]) == values[k],
    ensures
        row_alike(made_row(row, set, None, no_names(), values), row),
        forall|k: int|
            0 <= k < n ==> one(
                #[trigger] cell(made_row(row, set, None, no_names(), values), order_name(k)),
            ) == values[k],
{
    assert forall|i: int, j: int| 0 <= i < j < set.len() implies (#[trigger] set[i]).0 != (
    #[trigger] set[j]).0 by {
        lemma_order_name(i, j);
    }
    lemma_made_row(row, set, None, no_names(), values);
    lemma_all_stay();
    let r = made_row(row, set, None, no_names(), values);
    assert forall|name: Text| #[trigger] is_read(name) implies cell(r, name) == cell(row, name) by {
        assert forall|i: int| 0 <= i < set.len() implies (#[trigger] set[i]).0 != name by {
            lemma_order_name(i, i);
        }
    }
    assert forall|k: int| 0 <= k < n implies one(#[trigger] cell(r, order_name(k)))
        == values[k] by {
        assert(cell(r, set[k].0) == values[k]);
    }
}

// ---- What a table with one column written says
/// Whether a column that is known so may hold a value: one that Splunk has.
pub(in crate::spl) open spec fn is_held(column: Column, v: Value) -> bool {
    can_hold(column, v) && is_flat(v) && one(v) == v && as_splunk_holds(v)
}

/// The tables with one column written, of those that are allowed.
pub(in crate::spl) open spec fn written(
    may: spec_fn(Ground, Flow) -> bool,
    name: Text,
    column: Column,
    value: spec_fn(Ground, Record) -> Value,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        exists|was: Flow| #[trigger]
            may(g, was) && f.cols == set_layout(was.cols, name, column) && f.rows.len()
                == was.rows.len() && forall|i: int|
                0 <= i < f.rows.len() ==> row_alike(
                    #[trigger] f.rows[i],
                    lines::put(was.rows[i], column_of(name), value(g, was.rows[i])),
                )
}

/// The row with the column is one that an expression may be asked of.
pub(in crate::spl) proof fn lemma_set_row(
    g: Ground,
    of: Whole,
    cols: Layout,
    row: Record,
    name: Text,
    column: Column,
    v: Value,
)
    requires
        is_row(g, of, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        is_held(column, one(v)),
    ensures
        is_row(g, of, set_layout(cols, name, column), with(row, column_of(name), v)),
        row_alike(with(row, column_of(name), v), lines::put(row, column_of(name), v)),
{
    let (at, new, r) = (
        column_of(name),
        set_layout(cols, name, column),
        with(row, column_of(name), v),
    );
    lemma_written(row, at, v);
    lemma_put(row, at, v);
    let (x, y) = (on_row(asks_of(g, of), cols, row), on_row(asks_of(g, of), new, r));
    assert forall|n: Text| #[trigger]
        meaning::read(y, n) == (if n == at {
            one(v)
        } else {
            meaning::read(x, n)
        }) && is_flat(meaning::read(y, n)) by {
        lemma_reads_itself(r, n);
        lemma_reads_itself(row, n);
    }
    assert forall|n: Text| #[trigger] column_of(n) == at implies n == name by {
        lemma_column_of(n, name);
    }
    lemma_column_of(name, name);
    lemma_time_names();
    lemma_column_of(name, "_time"@);
    lemma_column_of(name, "_indextime"@);
    assert forall|n: Text| as_splunk_holds(#[trigger] meaning::field(y, n)) by {
        assert(as_splunk_holds(meaning::field(x, n)));
        if n == name {
            assert(meaning::place_of(new, n) == at);
        } else {
            assert(meaning::place_of(new, n) == meaning::place_of(cols, n));
            lemma_column_of(n, name);
        }
    }
    assert(laid_out(y)) by {
        assert forall|n: Text| #[trigger] new.known.contains_key(n) implies can_hold(
            new.known[n],
            meaning::read(y, column_of(n)),
        ) by {
            lemma_column_of(n, name);
            if n != name {
                assert(cols.known.contains_key(n));
            }
        }
        assert forall|n: Text| !#[trigger] meaning::may_have(new, n) implies meaning::read(
            y,
            column_of(n),
        ) is Missing by {
            lemma_column_of(n, name);
            assert(!meaning::may_have(cols, n));
        }
        assert forall|n: Text| !new.known.contains_key(n) implies can_hold(
            Column { kind: super::table::Kind::Text, list: true, evaluated: false },
            #[trigger] meaning::read(y, column_of(n)),
        ) by {
            lemma_column_of(n, name);
            assert(!cols.known.contains_key(n));
        }
        assert(new.clock is Own ==> cols.clock is Own);
        assert(is_arrival(new, "_indextime"@) ==> is_arrival(cols, "_indextime"@));
        assert(meaning::read(y, "$time"@) == meaning::read(x, "$time"@));
        assert(meaning::read(y, "$arrived"@) == meaning::read(x, "$arrived"@));
    }
}

/// A table with one column written has the rows of the table before, each with what the term is
/// worth of it. A list of one value stands for the value.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_put_flow(
    me: Lowering,
    from: Table,
    to: Table,
    name: Text,
    term: Term,
    column: Column,
    value: spec_fn(Ground, Record) -> Value,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        exists|pin: Table| #[trigger] put_from(from, pin, name, term, column, to),
        forall|g: Ground, a: Record, b: Record|
            row_alike(a, b) ==> #[trigger] value(g, a) == #[trigger] value(g, b),
        forall|w: World, here: Scope|
            has_plans(w, names(me)) && is_row(ground(w), me.whole(), cols_of(from), here.row)
                && is_among(loosely(may), ground(w), cols_of(from), here.row) ==> #[trigger] worth(
                w,
                term,
                here,
                value(ground(w), here.row),
            ),
        forall|g: Ground, row: Record|
            is_given(me, from, loosely(may), g, row) ==> is_held(
                column,
                one(#[trigger] value(g, row)),
            ),
    ensures
        flows(me, to, written(loosely(may), name, column, value)),
{
    let pin = choose|pin: Table| #[trigger] put_from(from, pin, name, term, column, to);
    let some = loosely(may);
    let (of, cols) = (me.whole(), cols_of(from));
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
    assert(runs_by_none(pin.order, seq![column_of(name)])) by {
        lemma_column_of(name, name);
        if let (Running::By(keys), Running::By(held)) = (from.order, pin.order) {
            if pins(from, pin) {
                assert forall|k: int| 0 <= k < held@.len() implies !names_field(
                    (#[trigger] held@[k]).0.formal(),
                    column_of(name),
                ) by {
                    assert(held@[k].0.formal() == field_json(order_name(k)));
                    lemma_field_json(order_name(k));
                    lemma_order_name(k, k);
                }
            }
        }
    }
    let at = column_of(name);
    let set = seq![(at, term.formal())];
    let values = |g: Ground, row: Record| seq![value(g, row)];
    let made = |g: Ground, row: Record| made_row(row, set, None, no_names(), values(g, row));
    assert forall|g: Ground, row: Record| is_plain_row(row) implies #[trigger] made(g, row) == with(
        row,
        at,
        value(g, row),
    ) by {
        lemma_one_set(row, set, value(g, row));
    }
    lemma_maps_made(me, pin, to, some, seq![term], set, None, no_names(), values, made);
    assert forall|g: Ground, row: Record| is_given(me, pin, some, g, row) implies is_row(
        g,
        of,
        cols_of(to),
        #[trigger] made(g, row),
    ) by {
        lemma_set_row(g, of, cols, row, name, column, value(g, row));
    }
    let more = written(some, name, column, value);
    assert forall|g: Ground, f: Flow| #[trigger]
        some(g, f) && f.cols == cols && is_run(me, g) && rows_in(g, of, f) implies more(
        g,
        made_flow(g, made, cols_of(to), f),
    ) by {
        let r = made_flow(g, made, cols_of(to), f);
        assert forall|i: int| 0 <= i < r.rows.len() implies row_alike(
            #[trigger] r.rows[i],
            lines::put(f.rows[i], at, value(g, f.rows[i])),
        ) by {
            let row = f.rows[i];
            assert(f.rows.contains(row));
            assert(is_among(some, g, cols, row));
            assert(r.rows[i] == made(g, row));
            lemma_set_row(g, of, cols, row, name, column, value(g, row));
        }
        assert(some(g, f));
    }
    if let Running::By(keys) = pin.order {
        assert(seq![at][0] == at);
        assert forall|g: Ground, row: Record, k: int, n: Text|
            is_given(me, pin, some, g, row) && 0 <= k < keys@.len() && names_field(
                (#[trigger] keys@[k]).0.formal(),
                n,
            ) implies column_at(Value::Map(#[trigger] made(g, row)), n) == #[trigger] column_at(
            Value::Map(row),
            n,
        ) by {
            assert(n != at) by {
                assert(runs_by_none(pin.order, seq![at]));
                assert(!names_field(keys@[k].0.formal(), seq![at][0]));
            }
            lemma_written(row, at, value(g, row));
            lemma_reads_itself(row, n);
            lemma_reads_itself(made(g, row), n);
        }
    }
    lemma_mapped_flow(me, pin, to, made, some, more);
}

/// A row with one column set.
proof fn lemma_one_set(row: Record, set: Seq<(Text, formal::Json)>, v: Value)
    requires
        is_plain_row(row),
        set.len() == 1,
    ensures
        made_row(row, set, None, no_names(), seq![v]) == with(row, set[0].0, v),
{
    crate::told::applied::lemma_staying_less(row, no_names(), no_names());
    let one = Seq::new(1, |k: int| (set[k].0, seq![v][k]));
    reveal_with_fuel(opentide_semantics::value::over, 2);
    assert(one.drop_last() =~= Seq::empty());
}

} // verus!
