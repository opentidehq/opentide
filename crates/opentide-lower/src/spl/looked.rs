//! `lookup`: fields of the row of a lookup file whose keys have the values of a row's fields.
//!
//! What is proved: a row whose fields find one row of the file gets the cells of the columns that
//! are asked for, and none where a cell is empty; a row whose fields find none loses the fields,
//! or keeps them under `OUTPUTNEW`; a row that lacks one of the fields stays as it is; and the
//! rows keep their order.
//!
//! What is taken for granted of a row ([`lookup_in_reach`]): each of the fields has one value at
//! most, and the values find one row of the file at most. What several rows give comes in the
//! order of the file, which a module does not know. The cells of a file are texts.
//!
//! Left out of what is said, by name ([`told_lookup`]): any option but `local` and `update`, and
//! what the meaning leaves out of `lookup_said`: a name that is no file's (`.csv`), no output, a
//! name with a wildcard, two outputs of one name, and `_time` or `_indextime` as an output.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, Table as Tuples, Tuple, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table as gives_table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::merged;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column as column_at, one};
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::cells::{cell, lemma_reads_itself};
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::expression::captured::lemma_plain_field;
use super::expression::choose::or_else;
#[cfg(verus_keep_ghost)]
use super::expression::said::lemma_field_told;
#[cfg(verus_keep_ghost)]
use super::extracted_said::lemma_field_cell;
use super::filed::names_file;
#[cfg(verus_keep_ghost)]
use super::filed::{files_hold_texts, held_at};
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_splunk, asks_of, cols_of, each_from, flows, is_among, is_given, is_row, is_run, lemma_asked,
    lemma_declared, lemma_each_flow, lemma_goes_on_itself, lemma_mapped_flow, lemma_wider_flow,
    made_flow, makes_each, names, names_field, one_of_each, rows_in,
};
#[cfg(verus_keep_ghost)]
use super::found::{
    are_passed, finds, firsts, found_row, hidden_name, key_name, lemma_hidden_name, lemma_passed_in,
};
use super::found::{finder, hidden, key_param};
#[cfg(verus_keep_ghost)]
use super::looked_said::{
    Looks, are_columns, are_there, brought, dropped, found_of, is_look_row, last_row,
    lemma_last_row, lemma_look_reached, lemma_looked_up, lemma_mid_row, lemma_texts_after,
    looks_of, lookup_in_reach, mid_row, seconds, side, sides, texts_after, told_lookup,
    written_value, written_values,
};
#[cfg(verus_keep_ghost)]
use super::mapped::{lemma_maps_dropping, lemma_maps_made, maps, sets};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::joined::{is_file, looked_up, lookup_said, pair};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{options_in, starred, writable};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, command, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Layout, column_of, field, known_of, may_have, place_of, plain as as_splunk_has,
};
use super::pins::pinned;
#[cfg(verus_keep_ghost)]
use super::pins::{
    field_json, flow_alike, lemma_field_json, lemma_pinned_flow, loosely, order_name, pins,
    row_alike, runs_by_none,
};
#[cfg(verus_keep_ghost)]
use super::plain::Does;
use super::plain::{Lookup, Stage};
#[cfg(verus_keep_ghost)]
use super::staged::{given, in_reach, reached, stage_said};
#[cfg(verus_keep_ghost)]
use super::stopped::carries;
#[cfg(verus_keep_ghost)]
use super::table::Running;
use super::table::{Column, Kind, Table, own, read_column};
use super::time::characters;
#[cfg(verus_keep_ghost)]
use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{is_node, lemma_apply_says};
#[cfg(verus_keep_ghost)]
use crate::made::{each, each_pair, each_says, says, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::applied::{beside, is_run_of, passed_in};
#[cfg(verus_keep_ghost)]
use crate::told::joined::{laid, lemma_apply_runs, run_gives, run_place};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans, lemma_node};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_all_tells, lemma_present_tells, tells, there, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words::JoinKind;
#[cfg(verus_keep_ghost)]
use crate::worked::one_case;
use crate::worked::only_where;

verus! {

// ---- What is known of the terms
/// Whether a row is one that the terms are asked of.
pub(in crate::spl) open spec fn stands_on(
    me: Lowering,
    table: Table,
    w: World,
    here: Scope,
) -> bool {
    &&& me.elements() == Map::<Text, Text>::empty()
    &&& has_plans(w, names(me))
    &&& is_row(ground(w), me.whole(), cols_of(table), here.row)
}

/// Whether a term has what a field holds, as Splunk has it.
spec fn is_side(me: Lowering, table: Table, term: Term, name: Text) -> bool {
    forall|w: World, here: Scope| #[trigger]
        stands_on(me, table, w, here) ==> worth(w, term, here, side(cols_of(table), here.row, name))
}

/// Whether these are the parameters of some fields.
spec fn are_params(
    me: Lowering,
    table: Table,
    params: Seq<(String, Term)>,
    fields: Seq<Text>,
) -> bool {
    &&& params.len() == fields.len()
    &&& forall|i: int|
        0 <= i < params.len() ==> (#[trigger] params[i]).0@ == key_name(i) && is_side(
            me,
            table,
            params[i].1,
            fields[i],
        )
}

/// Whether a condition says that each of some fields has a value.
pub(in crate::spl) open spec fn asks_there(
    me: Lowering,
    table: Table,
    of: Predicate,
    fields: Seq<Text>,
) -> bool {
    forall|w: World, here: Scope| #[trigger]
        stands_on(me, table, w, here) ==> true_when(
            w,
            of,
            here,
            are_there(cols_of(table), here.row, fields),
        )
}

/// Whether a term has what a field is given.
spec fn is_written(me: Lowering, table: Table, term: Term, of: Looks, i: int) -> bool {
    forall|w: World, here: Scope| #[trigger]
        stands_on(me, table, w, here) ==> worth(
            w,
            term,
            here,
            written_value(cols_of(table), of, here.row, i),
        )
}

/// Whether these are the first of the fields that are written.
spec fn are_written(
    me: Lowering,
    table: Table,
    set: Seq<(String, Term)>,
    of: Looks,
    n: int,
) -> bool {
    &&& set.len() == n
    &&& forall|i: int|
        0 <= i < n ==> (#[trigger] set[i]).0@ == column_of(of.into[i]) && is_written(
            me,
            table,
            set[i].1,
            of,
            i,
        )
}

/// The columns that a `lookup` writes, those of the module's own among them.
spec fn lost_by(of: Looks) -> Seq<Text> {
    Seq::new(of.into.len(), |i: int| column_of(of.into[i])) + Seq::new(
        of.into.len(),
        |i: int| hidden_name(i),
    )
}

} // verus!

// ---- The code
/// Whether a `lookup` has no option but these two.
#[verus_spec(r => ensures r == options_in(*of, seq!["local"@, "update"@]))]
fn only_local(of: &Stage) -> bool {
    let (mut local, mut update) = (false, false);
    let mut i = 0;
    proof_decl! { let ghost (known, all) = (seq!["local"@, "update"@], of.options@); }
    proof! {
        reveal_strlit("local");
        reveal_strlit("update");
        assert(known[0] == "local"@ && known[1] == "update"@);
        assert("local"@.len() == 5 && "update"@.len() == 6);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all.len(),
            all == of.options@,
            known == seq!["local"@, "update"@],
            known[0] == "local"@ && known[1] == "update"@,
            "local"@.len() == 5 && "update"@.len() == 6,
            local == exists|k: int| 0 <= k < i && (#[trigger] all[k]).name@ == "local"@,
            update == exists|k: int| 0 <= k < i && (#[trigger] all[k]).name@ == "update"@,
            forall|k: int| 0 <= k < i ==> !(#[trigger] all[k]).joins && known.contains(all[k].name@),
            forall|k: int, j: int| 0 <= k < j < i ==> (#[trigger] all[k]).name@ != (#[trigger] all[j]).name@,
        decreases all.len() - i,
    ))]
    while i < of.options.len() {
        let one = &of.options[i];
        let name = one.name.as_str();
        let (is_local, is_update) = (name == "local", name == "update");
        proof! { assert(all[i as int] == *one); }
        if one.joins || is_local && local || is_update && update || !is_local && !is_update {
            proof! {
                if options_in(*of, known) {
                    assert(known.contains(all[i as int].name@));
                    let n = choose|n: int| 0 <= n < known.len() && known[n] == all[i as int].name@;
                    assert(n == 0 || n == 1);
                    let k = choose|k: int| 0 <= k < i && (#[trigger] all[k]).name@ == name@;
                    assert(of.options@[k].name@ != of.options@[i as int].name@);
                }
            }
            return false;
        }
        proof! {
            assert(known.contains(name@)) by {
                if is_local { assert(known[0] == name@); } else { assert(known[1] == name@); }
            }
        }
        local = local || is_local;
        update = update || is_update;
        i += 1;
    }
    proof! {
        assert forall|k: int, j: int| 0 <= k < all.len() && 0 <= j < all.len() && j != k
            implies (#[trigger] all[j]).name@ != (#[trigger] all[k]).name@ by {
            if j < k { assert(all[j].name@ != all[k].name@); } else { assert(all[k].name@ != all[j].name@); }
        }
    }
    true
}

/// Whether a name is one field's: it has a letter, and no wildcard.
#[verus_spec(r => ensures r == (name@.len() > 0 && !starred(name@)))]
pub(super) fn is_one(name: &str) -> bool {
    let all = characters(name);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == name@,
            forall|k: int| 0 <= k < i ==> all@[k] != '*',
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i] == '*' {
            proof! { assert(name@.contains('*')) by { assert(name@[i as int] == '*'); } }
            return false;
        }
        i += 1;
    }
    !all.is_empty()
}

/// Whether the names of a `lookup` are what it is proved for.
#[verus_spec(r => ensures r == lookup_said(cols_of(*table), *asks))]
fn can_look(asks: &Lookup, table: &Table) -> bool {
    let named = match &asks.name {
        Some(name) => names_file(name),
        None => false,
    };
    named
        && !asks.keys.is_empty()
        && !asks.outputs.is_empty()
        && are_named(&asks.keys)
        && are_named(&asks.outputs)
        && are_free(&asks.outputs, table)
}

/// Whether each name of some pairs is one field's.
#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < of@.len() ==> {
            let (column, name) = pair(#[trigger] of@[i]);
            column.len() > 0 && name.len() > 0 && !starred(column) && !starred(name)
        },
)]
fn are_named(of: &[(String, String)]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> {
                let (column, name) = pair(#[trigger] of@[k]);
                column.len() > 0 && name.len() > 0 && !starred(column) && !starred(name)
            },
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { assert(pair(of@[i as int]) == (of@[i as int].0@, of@[i as int].1@)); }
        if !is_one(&of[i].0) || !is_one(&of[i].1) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether each field that is written may be, and is written once.
#[verus_spec(r =>
    ensures
        r == ((forall|i: int| 0 <= i < of@.len() ==> writable(cols_of(*table), pair(#[trigger] of@[i]).1))
            && forall|i: int, j: int| 0 <= i < j < of@.len() ==> pair(#[trigger] of@[i]).1 != pair(#[trigger] of@[j]).1),
)]
fn are_free(of: &[(String, String)], table: &Table) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> writable(cols_of(*table), pair(#[trigger] of@[k]).1),
            forall|k: int, j: int| 0 <= k < j < i ==> pair(#[trigger] of@[k]).1 != pair(#[trigger] of@[j]).1,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let name = of[i].1.as_str();
        proof! { assert(pair(of@[i as int]).1 == name@); }
        if matches!(table.column(name).kind, Kind::Time) {
            return false;
        }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= i < of@.len(),
                name@ == pair(of@[i as int]).1,
                forall|j: int| 0 <= j < k ==> pair(#[trigger] of@[j]).1 != name@,
            decreases i - k,
        ))]
        while k < i {
            proof! { assert(pair(of@[k as int]).1 == of@[k as int].1@); }
            if of[k].1.as_str() == name {
                return false;
            }
            k += 1;
        }
        i += 1;
    }
    true
}

/// The columns that change.
#[verus_spec(r => ensures texts_of(r@) == lost_by(looks_of(*asks)))]
fn lost(asks: &Lookup) -> Vec<String> {
    let mut r: Vec<String> = Vec::new();
    let mut i = 0;
    proof_decl! { let ghost n = asks.outputs@.len() as int; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= asks.outputs@.len(),
            r@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] r@[k])@ == column_of(asks.outputs@[k].1@),
        decreases asks.outputs@.len() - i,
    ))]
    while i < asks.outputs.len() {
        r.push(own(&asks.outputs[i].1));
        i += 1;
    }
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= n,
            n == asks.outputs@.len(),
            r@.len() == n + k,
            forall|j: int| 0 <= j < n ==> (#[trigger] r@[j])@ == column_of(asks.outputs@[j].1@),
            forall|j: int| n <= j < n + k ==> (#[trigger] r@[j])@ == hidden_name(j - n),
        decreases n - k,
    ))]
    while k < asks.outputs.len() {
        r.push(hidden(k));
        k += 1;
    }
    proof! { assert(texts_of(r@) =~= lost_by(looks_of(*asks))); }
    r
}

/// The columns of the module's own that go at the end.
#[verus_spec(r => ensures texts_of(r@) == dropped(looks_of(*asks)).names)]
fn hidden_ones(asks: &Lookup) -> Vec<String> {
    let mut r: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= asks.outputs@.len(),
            r@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] r@[k])@ == hidden_name(k),
        decreases asks.outputs@.len() - i,
    ))]
    while i < asks.outputs.len() {
        r.push(hidden(i));
        i += 1;
    }
    proof! { assert(texts_of(r@) =~= dropped(looks_of(*asks)).names); }
    r
}

/// What a field holds.
#[verus_spec(r => ensures is_side(*me, *table, r, name@))]
fn side_of(me: &Lowering<'_>, table: &Table, name: &str) -> Term {
    let read = me.field(name, table);
    let r = read.plain();
    proof! {
        let cols = cols_of(*table);
        assert forall|w: World, here: Scope| #[trigger] stands_on(*me, *table, w, here)
            implies worth(w, r, here, side(cols, here.row, name@)) by {
            let s = asks_of(ground(w), me.whole());
            let on = on_row(s, cols, here.row);
            lemma_asked(*me, *table, w, here);
            assert(me.fits(*table, on, w, here));
            assert(worth(w, read.term, here, field(on, name@)));
            lemma_field_told(*me, *table, on, w, here, name@, read);
            lemma_plain_field(read, w, here, field(on, name@));
            lemma_field_cell(s, cols, here.row, name@);
        }
    }
    r
}

/// The values of the keys, as parameters.
#[verus_spec(r => ensures are_params(*me, *table, r@, seconds(keys@)))]
fn params_of(me: &Lowering<'_>, table: &Table, keys: &[(String, String)]) -> Vec<(String, Term)> {
    let mut params: Vec<(String, Term)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            params@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] params@[k]).0@ == key_name(k)
                && is_side(*me, *table, params@[k].1, seconds(keys@)[k]),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        let of = side_of(me, table, &keys[i].1);
        proof! { assert(seconds(keys@)[i as int] == keys@[i as int].1@); }
        params.push((key_param(i), of));
        i += 1;
    }
    params
}

/// Whether each key has a value.
#[verus_spec(r => ensures asks_there(*me, *table, r, seconds(keys@)))]
pub(super) fn all_there(me: &Lowering<'_>, table: &Table, keys: &[(String, String)]) -> Predicate {
    let mut tests: Vec<Predicate> = Vec::new();
    let mut i = 0;
    proof_decl! { let ghost fields = seconds(keys@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            tests@.len() == i,
            fields == seconds(keys@),
            forall|k: int, w: World, here: Scope| #![trigger tests@[k], stands_on(*me, *table, w, here)]
                0 <= k < i && stands_on(*me, *table, w, here) ==> true_when(w, tests@[k], here, there(side(cols_of(*table), here.row, fields[k]))),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        let of = side_of(me, table, &keys[i].1);
        proof! { assert(fields[i as int] == keys@[i as int].1@); }
        tests.push(is_present(of));
        i += 1;
    }
    proof_decl! { let ghost all = tests@; }
    let r = Predicate::all(tests);
    proof! {
        assert forall|w: World, here: Scope| #[trigger] stands_on(*me, *table, w, here)
            implies true_when(w, r, here, are_there(cols_of(*table), here.row, fields)) by {
            let (cols, row) = (cols_of(*table), here.row);
            let so = Seq::new(fields.len(), |k: int| there(side(cols, row, fields[k])));
            assert((forall|k: int| 0 <= k < so.len() ==> so[k]) == are_there(cols, row, fields)) by {
                if forall|k: int| 0 <= k < so.len() ==> so[k] {
                    assert forall|k: int| 0 <= k < fields.len() implies there(side(cols, row, #[trigger] fields[k])) by {
                        assert(so[k]);
                    }
                }
            }
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p)
                implies tells(w, p, here, are_there(cols, row, fields)) by {
                let ps = p->All_0;
                assert forall|k: int| 0 <= k < ps.len() implies tells(w, #[trigger] ps[k], here, so[k]) by {
                    assert(says(all[k].formal(), ps[k]));
                    assert(true_when(w, all[k], here, so[k]));
                }
                lemma_all_tells(w, ps, here, so);
            }
        }
    }
    r
}

/// Whether a term has a value.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> true_when(w, r, at, there(v)),
)]
fn is_present(of: Term) -> Predicate {
    let r = Predicate::present(of);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v)
            implies true_when(w, r, at, there(v)) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, there(v)) by {
                lemma_present_tells(w, p->Present_0, at, v);
            }
        }
    }
    r
}

/// What was found for a column, nothing where that is an empty list.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope| #[trigger] worth(w, r, here, brought(here.row, at as int)),
)]
fn brought_to(at: usize) -> Term {
    let place = hidden(at);
    let read = read_column(place.as_str());
    let twin = read.again();
    proof_decl! { let ghost (of, same) = (read, twin); }
    let there_is = is_present(twin);
    proof_decl! { let ghost test = there_is; }
    let r = only_where(there_is, read);
    proof! {
        assert forall|w: World, here: Scope| #[trigger] worth(w, r, here, brought(here.row, at as int)) by {
            let v = held_at(here.row, hidden_name(at as int));
            assert(super::table::reads(of, hidden_name(at as int)));
            assert(worth(w, of, here, v));
            assert(worth(w, same, here, v));
            assert(one_case(w, test, of, here, there(v), v));
        }
    }
    r
}

/// A value where a condition holds, and another elsewhere.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, holds: bool, a: Value, b: Value| #![trigger one_case(w, when, then, at, holds, a), worth(w, other, at, b)]
            one_case(w, when, then, at, holds, a) && worth(w, other, at, b) ==> worth(w, r, at, if holds { a } else { b }),
)]
fn either_of(when: Predicate, then: Term, other: Term) -> Term {
    let cases = vec![(when, then)];
    proof_decl! { let ghost given = cases@; }
    let r = Term::choose(cases, Some(other));
    proof! {
        assert forall|w: World, at: Scope, holds: bool, a: Value, b: Value| #![trigger one_case(w, when, then, at, holds, a), worth(w, other, at, b)]
            one_case(w, when, then, at, holds, a) && worth(w, other, at, b) implies worth(w, r, at, if holds { a } else { b }) by {
            let u = if holds { a } else { b };
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, u) by {
                let ps = x->Choose_0;
                let left = x->Choose_1;
                assert(given[0] == (when, then));
                assert(says(when.formal(), ps[0].0) && says_term(then.formal(), ps[0].1));
                assert(tells(w, ps[0].0, at, holds));
                assert(gives(w, ps[0].1, at, a));
                assert(gives(w, *left->Some_0, at, b));
                crate::told::algebra::lemma_choose_gives(w, ps, left, at, if holds { 0 } else { 1 }, seq![holds], u);
            }
        }
    }
    r
}

/// What one field is given.
#[verus_spec(r =>
    requires
        at < asks.outputs@.len(),
        asks_there(*me, *table, *keyed, seconds(asks.keys@)),
        writable(cols_of(*table), asks.outputs@[at as int].1@),
    ensures
        is_written(*me, *table, r, looks_of(*asks), at as int),
)]
fn write(me: &Lowering<'_>, table: &Table, asks: &Lookup, keyed: &Predicate, at: usize) -> Term {
    let name = asks.outputs[at].1.as_str();
    let new = brought_to(at);
    proof_decl! { let ghost (fresh, of) = (new, looks_of(*asks)); }
    proof! { assert(of.into[at as int] == name@); }
    if !table.may_have(name) {
        return new;
    }
    let old = side_of(me, table, name);
    proof_decl! { let ghost was = old; }
    proof! {
        assert forall|w: World, here: Scope| #[trigger] stands_on(*me, *table, w, here)
            implies worth(w, was, here, one(cell(here.row, column_of(name@)))) by {
            let cols = cols_of(*table);
            super::renamed::lemma_known_held(ground(w), me.whole(), cols, here.row, name@);
            let v = one(cell(here.row, place_of(cols, name@)));
            assert(place_of(cols, name@) == column_of(name@));
            assert(!(v is Time)) by {
                if v is Time { assert(opentide_semantics::value::listed(v)[0] == v); }
            }
        }
    }
    let when = keyed.again();
    proof_decl! { let ghost test = when; }
    let r = if asks.only_new {
        or_else(old, new)
    } else {
        either_of(when, new, old)
    };
    proof! {
        assert forall|w: World, here: Scope| #[trigger] stands_on(*me, *table, w, here)
            implies worth(w, r, here, written_value(cols_of(*table), of, here.row, at as int)) by {
            let b = one(cell(here.row, column_of(name@)));
            assert(worth(w, was, here, b));
            let a = brought(here.row, at as int);
            assert(worth(w, fresh, here, a));
            let so = are_there(cols_of(*table), here.row, of.fields);
            assert(true_when(w, *keyed, here, so));
            assert(true_when(w, test, here, so));
            assert(one_case(w, test, fresh, here, so, a));
        }
    }
    r
}

/// The fields that are written.
#[verus_spec(r =>
    requires
        lookup_said(cols_of(*table), *asks),
    ensures
        are_written(*me, *table, r@, looks_of(*asks), asks.outputs@.len() as int),
)]
fn written(me: &Lowering<'_>, table: &Table, asks: &Lookup) -> Vec<(String, Term)> {
    let keyed = all_there(me, table, &asks.keys);
    let mut set: Vec<(String, Term)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= asks.outputs@.len(),
            lookup_said(cols_of(*table), *asks),
            asks_there(*me, *table, keyed, seconds(asks.keys@)),
            are_written(*me, *table, set@, looks_of(*asks), i as int),
        decreases asks.outputs@.len() - i,
    ))]
    while i < asks.outputs.len() {
        proof! {
            assert(pair(asks.outputs@[i as int]).1 == asks.outputs@[i as int].1@);
            assert(looks_of(*asks).into[i as int] == asks.outputs@[i as int].1@);
        }
        let term = write(me, table, asks, &keyed, i);
        set.push((own(&asks.outputs[i].1), term));
        i += 1;
    }
    set
}

/// The table, of whose fields nothing is known where they are written.
#[verus_spec(r =>
    ensures
        r.plan == table.plan && r.order == table.order,
        cols_of(r) == texts_after(cols_of(table), seconds(outputs@)),
)]
fn unknown(table: Table, outputs: &[(String, String)]) -> Table {
    proof_decl! { let ghost (from, all) = (table, seconds(outputs@)); }
    let mut table = table;
    let mut i = 0;
    proof! { assert(all.take(0) =~= Seq::<Text>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= outputs@.len(),
            all == seconds(outputs@),
            table.plan == from.plan && table.order == from.order,
            cols_of(table) == texts_after(cols_of(from), all.take(i as int)),
        decreases outputs@.len() - i,
    ))]
    while i < outputs.len() {
        table.set(&outputs[i].1, Column::TEXT);
        proof! {
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == outputs@[i as int].1@);
        }
        i += 1;
    }
    proof! { assert(all.take(all.len() as int) =~= all); }
    table
}

verus! {

/// A lookup stops where the table that it looks for stops.
proof fn lemma_looks_stop(
    me: Lowering,
    from: Table,
    pin: Table,
    half: Table,
    to: Table,
    passed: Seq<(String, Term)>,
    inner: crate::form::Plan,
)
    requires
        super::pins::pins(from, pin) || pin == from,
        is_node(
            half.plan.formal(),
            "apply"@,
            seq![
                ("input"@, pin.plan.formal()),
                ("params"@, crate::made::each_pair(passed)),
                ("plan"@, inner.formal()),
                ("kind"@, crate::words::JoinKind::Left.formal()),
            ],
        ),
        super::stopped::is_over(to.plan.formal(), half.plan.formal()),
    ensures
        carries(me, from, me, to),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("params");
    reveal_strlit("plan");
    reveal_strlit("kind");
    assert("node"@[0] == 'n' && "input"@[0] == 'i' && "params"@[0] == 'p' && "plan"@[0] == 'p'
        && "kind"@[0] == 'k');
    super::flows::lemma_goes_on_itself(me);
    let fields = seq![
        ("input"@, pin.plan.formal()),
        ("params"@, crate::made::each_pair(passed)),
        ("plan"@, inner.formal()),
        ("kind"@, crate::words::JoinKind::Left.formal()),
    ];
    super::stopped::lemma_node_rests(half.plan.formal(), "apply"@, pin.plan.formal(), fields);
    super::stopped::lemma_rests_over(to.plan.formal(), half.plan.formal());
    super::stopped::lemma_rests_through(to.plan.formal(), half.plan.formal(), pin.plan.formal());
    if pin == from {
        super::stopped::lemma_carries_placed(me, from, pin);
    } else {
        super::stopped::lemma_carries_over(me, from, me, pin);
    }
    super::stopped::lemma_carries_rests(me, pin, me, to);
}

} // verus!

/// A `lookup` of a file.
#[verus_spec(r =>
    ensures
        match r {
            Ok(to) => carries(*me, table, *me, to) && forall|first: bool| #![trigger stage_said(*me, table, *me, to, *of, first)]
                of.does == Does::Lookup(Some(*asks)) ==> stage_said(*me, table, *me, to, *of, first),
            Err(from) => from == table && !told_lookup(cols_of(table), *of, *asks),
        },
)]
pub(super) fn looked(
    me: &Lowering<'_>,
    of: &Stage,
    asks: &Lookup,
    table: Table,
) -> Result<Table, Table> {
    if !only_local(of) || !can_look(asks, &table) {
        return Err(table);
    }
    let Some(name) = &asks.name else {
        return Err(table);
    };
    proof_decl! { let ghost from = table; }
    let gone = lost(asks);
    let pin = pinned(table, gone.as_slice());
    proof_decl! { let ghost pinned = pin; }
    let params = params_of(me, &pin, &asks.keys);
    let rows = finder(name, &asks.keys, &asks.outputs);
    let set = written(me, &pin, asks);
    let drop = hidden_ones(asks);
    let to = unknown(pin, &asks.outputs);
    proof_decl! { let ghost (passed, inner, made, left) = (params, rows, set@, drop@); }
    let beside = to.plan.apply(params, rows, true);
    proof_decl! { let ghost mid = beside; }
    let r = Table {
        plan: beside.replace(set, drop),
        columns: to.columns,
        closed: to.closed,
        clock: to.clock,
        arrival: to.arrival,
        order: to.order,
        listed: to.listed,
    };
    proof! {
        let looks = looks_of(*asks);
        let half = Table { plan: mid, ..pinned };
        lemma_maps_dropping(r.plan.formal(), half.plan.formal(), made, left, Seq::empty());
        assert(texts_of(Seq::<String>::empty()) =~= Seq::<Text>::empty());
        assert(maps(r.plan.formal(), half.plan.formal(), sets(made), None, dropped(looks)));
        assert(cols_of(pinned) == cols_of(from));
        assert(firsts(asks.outputs@) == looks.gives);
        assert(brings(*me, from, pinned, half, *asks, passed@, inner, made, r));
        lemma_looks_stop(*me, from, pinned, half, r, passed@, inner);
        assert forall|first: bool| #![trigger stage_said(*me, from, *me, r, *of, first)]
            of.does == Does::Lookup(Some(*asks)) implies stage_said(*me, from, *me, r, *of, first) by {
            lemma_looked(*me, from, pinned, half, r, *of, *asks, first, passed@, inner, made);
        }
    }
    Ok(r)
}

verus! {

/// Where a module runs, an environment answers as Splunk does.
proof fn lemma_run_answers(me: Lowering)
    ensures
        forall|g: Ground| #[trigger] is_run(me, g) ==> as_splunk(g),
{
    assert forall|g: Ground| #[trigger] is_run(me, g) implies as_splunk(g) by {
        let w = choose|w: World| #[trigger] has_plans(w, names(me)) && ground(w) == g;
        lemma_declared(me, w);
    }
}

/// What is said of the table after it: that with the keys of the order kept, the one with what
/// each row finds beside it, and the last.
spec fn brings(
    me: Lowering,
    from: Table,
    pin: Table,
    half: Table,
    asks: Lookup,
    params: Seq<(String, Term)>,
    inner: Plan,
    set: Seq<(String, Term)>,
    to: Table,
) -> bool {
    let of = looks_of(asks);
    let cols = cols_of(from);
    &&& lookup_said(cols, asks)
    &&& pins(from, pin) || pin == from && runs_by_none(from.order, lost_by(of))
    &&& cols_of(pin) == cols
    &&& cols_of(half) == cols
    &&& half.order == pin.order
    &&& is_node(
        half.plan.formal(),
        "apply"@,
        seq![
            ("input"@, pin.plan.formal()),
            ("params"@, each_pair(params)),
            ("plan"@, inner.formal()),
            ("kind"@, JoinKind::Left.formal()),
        ],
    )
    &&& are_params(me, pin, params, of.fields)
    &&& finds(inner.formal(), of.name, of.columns, of.gives)
    &&& are_written(me, pin, set, of, of.into.len() as int)
    &&& maps(to.plan.formal(), half.plan.formal(), sets(set), None, dropped(of))
    &&& cols_of(to) == texts_after(cols, of.into)
    &&& to.order == pin.order
}

// ---- Each row beside what it finds
/// The row with what it finds beside it, of each row.
spec fn beside_found(cols: Layout, of: Looks) -> spec_fn(Ground, Record) -> Record {
    |g: Ground, row: Record| mid_row(g, cols, of, row)
}

/// What the `apply` is read as.
proof fn lemma_apply_node(
    j: formal::Json,
    input: formal::Json,
    params: Seq<(String, Term)>,
    inner: formal::Json,
    p: means::Plan,
)
    requires
        is_node(
            j,
            "apply"@,
            seq![
                ("input"@, input),
                ("params"@, each_pair(params)),
                ("plan"@, inner),
                ("kind"@, JoinKind::Left.formal()),
            ],
        ),
        says_plan(j, p),
    ensures
        p matches means::Plan::Apply { input: q, params: of, plan, left, max, .. } && says_plan(
            input,
            *q,
        ) && says_plan(inner, *plan) && left && max is None && of.len() == params.len() && forall|
            i: int,
        |
            0 <= i < of.len() ==> (#[trigger] of[i]).0 == params[i].0@ && says_term(
                params[i].1.formal(),
                of[i].1,
            ),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("params");
    reveal_strlit("plan");
    reveal_strlit("kind");
    reveal_strlit("max");
    let members = seq![
        ("input"@, input),
        ("params"@, each_pair(params)),
        ("plan"@, inner),
        ("kind"@, JoinKind::Left.formal()),
    ];
    assert("input"@.len() == 5 && "params"@.len() == 6 && "plan"@.len() == 4 && "kind"@.len() == 4
        && "node"@.len() == 4 && "max"@.len() == 3);
    assert("plan"@[0] == 'p' && "kind"@[0] == 'k' && "node"@[0] == 'n');
    lemma_node(j, "apply"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "params"@ && members[2].0 == "plan"@
        && members[3].0 == "kind"@);
    assert(get(j, "max"@) is None);
    lemma_apply_says(j, p);
    if let means::Plan::Apply { params: of, left, .. } = p {
        reveal_strlit("left");
        reveal_strlit("inner");
        assert(JoinKind::Left.formal() == formal::Json::Str("left"@));
        assert("inner"@[0] != "left"@[0]);
        opentide_semantics::alike::lemma_word(JoinKind::Left, JoinKind::Left.formal());
        assert forall|i: int| 0 <= i < of.len() implies (#[trigger] of[i]).0 == params[i].0@
            && says_term(params[i].1.formal(), of[i].1) by {
            assert(each_pair(params)->List_0[i] == crate::made::pair(params[i]));
        }
    }
}

/// Each row gets what it finds beside it.
#[verifier::spinoff_prover]
proof fn lemma_makes_each(
    me: Lowering,
    pin: Table,
    half: Table,
    asks: Lookup,
    params: Seq<(String, Term)>,
    inner: Plan,
    some: spec_fn(Ground, Flow) -> bool,
    p: means::Plan,
)
    requires
        me.elements() == Map::<Text, Text>::empty(),
        lookup_said(cols_of(pin), asks),
        is_node(
            half.plan.formal(),
            "apply"@,
            seq![
                ("input"@, pin.plan.formal()),
                ("params"@, each_pair(params)),
                ("plan"@, inner.formal()),
                ("kind"@, JoinKind::Left.formal()),
            ],
        ),
        are_params(me, pin, params, looks_of(asks).fields),
        finds(inner.formal(), looks_of(asks).name, looks_of(asks).columns, looks_of(asks).gives),
        says_plan(half.plan.formal(), p),
        forall|g: Ground, row: Record|
            is_among(some, g, cols_of(pin), row) && as_splunk(g) ==> #[trigger] is_look_row(
                g,
                me,
                cols_of(pin),
                asks,
                row,
            ),
    ensures
        makes_each(me, pin, some, beside_found(cols_of(pin), looks_of(asks)), p),
{
    let of = looks_of(asks);
    let cols = cols_of(pin);
    let made = beside_found(cols, of);
    lemma_apply_node(half.plan.formal(), pin.plan.formal(), params, inner.formal(), p);
    if let means::Plan::Apply { input, params: given, plan, .. } = p {
        assert forall|w: World, at: Scope|
            #![trigger gives_table(w, p, at)]
            has_plans(w, names(me)) implies each_from(
            me,
            pin,
            some,
            made,
            w,
            gives_table(w, p, at),
        ) by {
            lemma_one_of_each(me, pin, asks, given, params, inner, some, p, w, at);
            let q = *input;
            let sub = at.part(0);
            assert(says_plan(pin.plan.formal(), q));
            assert(one_of_each(
                me,
                pin,
                some,
                made,
                ground(w),
                gives_table(w, q, sub),
                gives_table(w, p, at),
            ));
        }
    }
}

/// The same in one run, at one place.
#[verifier::spinoff_prover]
proof fn lemma_one_of_each(
    me: Lowering,
    pin: Table,
    asks: Lookup,
    given: Seq<(Text, means::Term)>,
    params: Seq<(String, Term)>,
    inner: Plan,
    some: spec_fn(Ground, Flow) -> bool,
    p: means::Plan,
    w: World,
    at: Scope,
)
    requires
        me.elements() == Map::<Text, Text>::empty(),
        lookup_said(cols_of(pin), asks),
        has_plans(w, names(me)),
        are_params(me, pin, params, looks_of(asks).fields),
        finds(inner.formal(), looks_of(asks).name, looks_of(asks).columns, looks_of(asks).gives),
        p matches means::Plan::Apply { params: g, plan, left, max, .. } && g == given && says_plan(
            inner.formal(),
            *plan,
        ) && left && max is None,
        given.len() == params.len(),
        forall|i: int|
            0 <= i < given.len() ==> (#[trigger] given[i]).0 == params[i].0@ && says_term(
                params[i].1.formal(),
                given[i].1,
            ),
        forall|g: Ground, row: Record|
            is_among(some, g, cols_of(pin), row) && as_splunk(g) ==> #[trigger] is_look_row(
                g,
                me,
                cols_of(pin),
                asks,
                row,
            ),
    ensures
        one_of_each(
            me,
            pin,
            some,
            beside_found(cols_of(pin), looks_of(asks)),
            ground(w),
            gives_table(w, *p->Apply_input, at.part(0)),
            gives_table(w, p, at),
        ),
{
    hide(mid_row);
    hide(is_look_row);
    lemma_run_answers(me);
    let of = looks_of(asks);
    let cols = cols_of(pin);
    let g = ground(w);
    let made = beside_found(cols, of);
    let (input, plan) = (*p->Apply_input, *p->Apply_plan);
    let source = gives_table(w, input, at.part(0));
    if let Ok(rows) = source {
        if forall|i: int|
            0 <= i < rows.len() ==> is_given(me, pin, some, g, #[trigger] rows[i].row) {
            let values = |row: Record| sides(cols, of, row);
            let good = |row: Record| is_given(me, pin, some, g, row);
            assert forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < given.len() implies #[trigger] gives(
                w,
                given[k].1,
                here,
                values(here.row)[k],
            ) by {
                assert(stands_on(me, pin, w, here));
                assert(is_side(me, pin, params[k].1, of.fields[k]));
                assert(worth(w, params[k].1, here, side(cols, here.row, of.fields[k])));
                assert(given[k].0 == params[k].0@);
            }
            assert forall|row: Record| (#[trigger] values(row)).len() == given.len() by {}
            lemma_apply_runs(w, p, at, values, good);
            let f = |i: int|
                run_gives(w, plan, at, i, rows[i], passed_in(given, values(rows[i].row)), true);
            let out = Seq::new(rows.len(), |i: int| f(i)->Ok_0[0]);
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] f(i) == Ok::<Tuples, Stop>(
                seq![out[i]],
            ) && out[i].row == made(g, rows[i].row) by {
                assert(is_given(me, pin, some, g, rows[i].row));
                lemma_one_run(me, cols, asks, given, inner, w, plan, at, i, rows[i]);
            }
            crate::told::lemma_each_one(rows.len(), f, out);
            assert(out.take(rows.len() as int) =~= out);
        }
    }
}

/// What one run gives.
#[verifier::spinoff_prover]
proof fn lemma_one_run(
    me: Lowering,
    cols: Layout,
    asks: Lookup,
    given: Seq<(Text, means::Term)>,
    inner: Plan,
    w: World,
    plan: means::Plan,
    at: Scope,
    i: int,
    row: Tuple,
)
    requires
        is_look_row(ground(w), me, cols, asks, row.row),
        finds(inner.formal(), looks_of(asks).name, looks_of(asks).columns, looks_of(asks).gives),
        says_plan(inner.formal(), plan),
        given.len() == asks.keys@.len(),
        forall|k: int| 0 <= k < given.len() ==> (#[trigger] given[k]).0 == key_name(k),
    ensures
        run_gives(
            w,
            plan,
            at,
            i,
            row,
            passed_in(given, sides(cols, looks_of(asks), row.row)),
            true,
        ) matches Ok(out) && out.len() == 1 && out[0].row == mid_row(
            ground(w),
            cols,
            looks_of(asks),
            row.row,
        ) && out == seq![out[0]],
{
    let of = looks_of(asks);
    let held = sides(cols, of, row.row);
    let passed = passed_in(given, held);
    let here = run_place(at, i, row.row, passed);
    assert forall|k: int| 0 <= k < held.len() implies !(#[trigger] held[k] is List) by {
        super::looked_said::lemma_side_there(ground(w), me, cols, asks, row.row, k);
    }
    assert(is_run_of(here, at, passed));
    lemma_passed_in(at, here, given, held);
    let found = gives_table(w, plan, here)->Ok_0;
    assert(found.len() == 1 && found[0].row == found_row(
        found_of(ground(w), cols, of, row.row),
        of.gives,
    ));
    let out = laid(row, found, true);
    assert(out =~= seq![out[0]]);
}

// ---- The stage
/// The keys of the order name no column that the stage changes.
proof fn lemma_keys_apart(from: Table, pin: Table, of: Looks)
    requires
        pins(from, pin) || pin == from && runs_by_none(from.order, lost_by(of)),
    ensures
        pin.order matches Running::By(keys) ==> forall|k: int, n: Text|
            #![trigger names_field(keys@[k].0.formal(), n)]
            0 <= k < keys@.len() && names_field(keys@[k].0.formal(), n) ==> !lost_by(of).contains(
                n,
            ),
{
    if let Running::By(keys) = pin.order {
        let lost = lost_by(of);
        assert forall|k: int, n: Text|
            #![trigger names_field(keys@[k].0.formal(), n)]
            0 <= k < keys@.len() && names_field(keys@[k].0.formal(), n) implies !lost.contains(
            n,
        ) by {
            if lost.contains(n) {
                let i = choose|i: int| 0 <= i < lost.len() && lost[i] == n;
                if pins(from, pin) {
                    assert(keys@[k].0.formal() == field_json(order_name(k)));
                    lemma_field_json(order_name(k));
                    assert(n == order_name(k));
                    let m = of.into.len();
                    if i < m {
                        super::cells::lemma_column_of(of.into[i], of.into[i]);
                        super::pins::lemma_pinned_keys(from, pin);
                    } else {
                        lemma_hidden_name(i - m, k);
                    }
                } else {
                    assert(!names_field(keys@[k].0.formal(), lost[i]));
                }
            }
        }
    }
}

/// A row of a table that is read is one that the terms are asked of.
proof fn lemma_among_look(
    me: Lowering,
    cols: Layout,
    asks: Lookup,
    some: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    row: Record,
)
    requires
        as_splunk(g),
        is_among(some, g, cols, row),
        forall|f: Flow, i: int|
            some(g, f) && f.cols == cols && 0 <= i < f.rows.len() ==> is_look_row(
                g,
                me,
                cols,
                asks,
                #[trigger] f.rows[i],
            ),
    ensures
        is_look_row(g, me, cols, asks, row),
{
    let f = choose|f: Flow| #[trigger] some(g, f) && f.cols == cols && f.rows.contains(row);
    let i = choose|i: int| 0 <= i < f.rows.len() && f.rows[i] == row;
    assert(is_look_row(g, me, cols, asks, f.rows[i]));
}

/// The tables that the stage reads: like one that is allowed, each row one that is in reach.
spec fn read_flows(
    me: Lowering,
    cols: Layout,
    asks: Lookup,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        exists|was: Flow| #[trigger]
            may(g, was) && flow_alike(f, was) && (f.cols == cols && as_splunk(g) ==> forall|i: int|
                0 <= i < f.rows.len() ==> is_look_row(g, me, cols, asks, #[trigger] f.rows[i])
                    && is_look_row(g, me, cols, asks, was.rows[i]))
}

/// The table that is read.
#[verifier::spinoff_prover]
proof fn lemma_read_flow(
    me: Lowering,
    from: Table,
    pin: Table,
    of: Stage,
    asks: Lookup,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        me.elements() == Map::<Text, Text>::empty(),
        reached(me.whole(), cols_of(from), of, may),
        of.does == Does::Lookup(Some(asks)),
        lookup_said(cols_of(from), asks),
        pins(from, pin) || pin == from,
        cols_of(pin) == cols_of(from),
    ensures
        flows(me, pin, read_flows(me, cols_of(from), asks, may)),
{
    hide(lookup_said);
    hide(lookup_in_reach);
    let (whole, cols) = (me.whole(), cols_of(from));
    let some = read_flows(me, cols, asks, may);
    let fair = |g: Ground, f: Flow| may(g, f) && rows_in(g, whole, f);
    assert(flows(me, from, fair)) by {
        lemma_wider_flow(me, from, may, fair);
    }
    let near = loosely(fair);
    assert(flows(me, pin, near)) by {
        if pins(from, pin) {
            lemma_pinned_flow(me, from, pin, fair);
        } else {
            assert forall|g: Ground, f: Flow| #[trigger]
                fair(g, f) && rows_in(g, whole, f) implies near(g, f) by {
                assert(flow_alike(f, f));
            }
            lemma_wider_flow(me, pin, fair, near);
        }
    }
    assert forall|g: Ground, f: Flow| #[trigger] near(g, f) && rows_in(g, whole, f) implies some(
        g,
        f,
    ) by {
        let was = choose|was: Flow| #[trigger] fair(g, was) && flow_alike(f, was);
        assert(may(g, was));
        if f.cols == cols && as_splunk(g) {
            assert forall|i: int| 0 <= i < f.rows.len() implies is_look_row(
                g,
                me,
                cols,
                asks,
                #[trigger] f.rows[i],
            ) && is_look_row(g, me, cols, asks, was.rows[i]) by {
                assert(row_alike(f.rows[i], was.rows[i]));
                assert(is_row(g, whole, cols, was.rows[i]));
                assert(in_reach(asks_of(g, whole), cols, of, was.rows[i]));
                lemma_look_reached(g, me, cols, asks, f.rows[i], was.rows[i]);
                assert(row_alike(was.rows[i], was.rows[i]));
                lemma_look_reached(g, me, cols, asks, was.rows[i], was.rows[i]);
            }
        }
    }
    lemma_wider_flow(me, pin, near, some);
}

/// The tables with what each row finds beside it.
spec fn mid_flows(cols: Layout, of: Looks, some: spec_fn(Ground, Flow) -> bool) -> spec_fn(
    Ground,
    Flow,
) -> bool {
    |g: Ground, f: Flow|
        exists|was: Flow| #[trigger]
            some(g, was) && was.cols == cols && f.cols == cols && f.rows.len() == was.rows.len()
                && forall|i: int|
                0 <= i < f.rows.len() ==> #[trigger] f.rows[i] == mid_row(g, cols, of, was.rows[i])
}

/// The table with what each row finds beside it.
#[verifier::spinoff_prover]
proof fn lemma_half_flow(
    me: Lowering,
    from: Table,
    pin: Table,
    half: Table,
    asks: Lookup,
    params: Seq<(String, Term)>,
    inner: Plan,
    set: Seq<(String, Term)>,
    to: Table,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        me.elements() == Map::<Text, Text>::empty(),
        brings(me, from, pin, half, asks, params, inner, set, to),
        flows(me, pin, read_flows(me, cols_of(from), asks, may)),
    ensures
        flows(
            me,
            half,
            mid_flows(cols_of(from), looks_of(asks), read_flows(me, cols_of(from), asks, may)),
        ),
{
    hide(is_look_row);
    hide(mid_row);
    lemma_run_answers(me);
    let (of, cols) = (looks_of(asks), cols_of(from));
    let some = read_flows(me, cols, asks, may);
    let more = mid_flows(cols, of, some);
    let made = beside_found(cols, of);
    assert forall|g: Ground, row: Record|
        is_among(some, g, cols, row) && as_splunk(g) implies #[trigger] is_look_row(
        g,
        me,
        cols,
        asks,
        row,
    ) by {
        lemma_among_look(me, cols, asks, some, g, row);
    }
    assert forall|p: means::Plan| #[trigger] says_plan(half.plan.formal(), p) implies makes_each(
        me,
        pin,
        some,
        made,
        p,
    ) by {
        lemma_makes_each(me, pin, half, asks, params, inner, some, p);
    }
    assert forall|g: Ground, row: Record| is_given(me, pin, some, g, row) implies is_row(
        g,
        me.whole(),
        cols,
        #[trigger] made(g, row),
    ) by {
        assert(is_look_row(g, me, cols, asks, row));
        lemma_mid_row(g, me, cols, asks, row);
    }
    assert forall|g: Ground, f: Flow| #[trigger]
        some(g, f) && f.cols == cols && is_run(me, g) && rows_in(g, me.whole(), f) implies more(
        g,
        made_flow(g, made, cols, f),
    ) by {
        let r = made_flow(g, made, cols, f);
        assert forall|i: int| 0 <= i < r.rows.len() implies #[trigger] r.rows[i] == mid_row(
            g,
            cols,
            of,
            f.rows[i],
        ) by {}
    }
    lemma_keys_apart(from, pin, of);
    if let Running::By(keys) = pin.order {
        assert forall|g: Ground, row: Record, k: int, n: Text|
            is_given(me, pin, some, g, row) && 0 <= k < keys@.len() && names_field(
                (#[trigger] keys@[k]).0.formal(),
                n,
            ) implies column_at(Value::Map(#[trigger] made(g, row)), n) == #[trigger] column_at(
            Value::Map(row),
            n,
        ) by {
            assert(is_look_row(g, me, cols, asks, row));
            lemma_mid_row(g, me, cols, asks, row);
            let lost = lost_by(of);
            assert forall|j: int| 0 <= j < asks.outputs@.len() implies #[trigger] hidden_name(j)
                != n by {
                assert(lost[of.into.len() + j] == hidden_name(j));
            }
            assert(super::cells::is_plain_row(row));
            lemma_reads_itself(row, n);
            lemma_reads_itself(made(g, row), n);
        }
    }
    lemma_each_flow(me, pin, half, made, some, more);
}

/// The stage has done what it promises.
#[verifier::spinoff_prover]
proof fn lemma_looked(
    me: Lowering,
    from: Table,
    pin: Table,
    half: Table,
    to: Table,
    of: Stage,
    asks: Lookup,
    first: bool,
    params: Seq<(String, Term)>,
    inner: Plan,
    set: Seq<(String, Term)>,
)
    requires
        of.does == Does::Lookup(Some(asks)),
        options_in(of, seq!["local"@, "update"@]),
        brings(me, from, pin, half, asks, params, inner, set, to),
    ensures
        stage_said(me, from, me, to, of, first),
{
    hide(mid_flows);
    lemma_goes_on_itself(me);
    assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
        flows(me, from, may) && reached(me.whole(), cols_of(from), of, may) implies flows(
        me,
        to,
        given(me.whole(), of, first, may),
    ) by {
        assert(me.elements() == Map::<Text, Text>::empty()) by {
            reveal(flows);
        }
        lemma_read_flow(me, from, pin, of, asks, may);
        lemma_half_flow(me, from, pin, half, asks, params, inner, set, to, may);
        let more = given(me.whole(), of, first, may);
        let (cols, looks) = (cols_of(from), looks_of(asks));
        assert forall|g: Ground, f: Flow| #[trigger]
            mid_flows(cols, looks, read_flows(me, cols, asks, may))(g, f) && f.cols == cols
                && is_run(me, g) && rows_in(g, me.whole(), f) implies more(
            g,
            made_flow(g, last_made(cols, looks, sets(set)), cols_of(to), f),
        ) by {
            lemma_run_answers(me);
            lemma_given_flow(me, to, of, asks, first, sets(set), may, cols, g, f);
        }
        lemma_last_flow(me, from, pin, half, to, asks, params, inner, set, may, more);
    }
}

/// A row that stands in the middle is made of one that is in reach.
proof fn lemma_among_mid(
    me: Lowering,
    cols: Layout,
    asks: Lookup,
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    row: Record,
) -> (base: Record)
    requires
        as_splunk(g),
        is_among(mid_flows(cols, looks_of(asks), read_flows(me, cols, asks, may)), g, cols, row),
    ensures
        is_look_row(g, me, cols, asks, base),
        row == mid_row(g, cols, looks_of(asks), base),
{
    let some = read_flows(me, cols, asks, may);
    let mid = mid_flows(cols, looks_of(asks), some);
    let f = choose|f: Flow| #[trigger] mid(g, f) && f.cols == cols && f.rows.contains(row);
    let i = choose|i: int| 0 <= i < f.rows.len() && f.rows[i] == row;
    let was = choose|was: Flow| #[trigger]
        some(g, was) && was.cols == cols && f.cols == cols && f.rows.len() == was.rows.len()
            && forall|i: int|
            0 <= i < f.rows.len() ==> #[trigger] f.rows[i] == mid_row(
                g,
                cols,
                looks_of(asks),
                was.rows[i],
            );
    assert(f.rows[i] == mid_row(g, cols, looks_of(asks), was.rows[i]));
    assert(is_look_row(g, me, cols, asks, was.rows[i]));
    was.rows[i]
}

/// The last plan makes each row as [`last_made`] does.
#[verifier::spinoff_prover]
proof fn lemma_last_mapped(
    me: Lowering,
    from: Table,
    pin: Table,
    half: Table,
    to: Table,
    asks: Lookup,
    params: Seq<(String, Term)>,
    inner: Plan,
    set: Seq<(String, Term)>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        me.elements() == Map::<Text, Text>::empty(),
        brings(me, from, pin, half, asks, params, inner, set, to),
    ensures
        forall|p: means::Plan| #[trigger]
            says_plan(to.plan.formal(), p) ==> super::flows::is_mapped(
                me,
                half,
                to,
                mid_flows(cols_of(from), looks_of(asks), read_flows(me, cols_of(from), asks, may)),
                last_made(cols_of(from), looks_of(asks), sets(set)),
                p,
            ),
{
    hide(is_look_row);
    hide(mid_row);
    hide(written_value);
    hide(last_row);
    let (looks, cols, whole) = (looks_of(asks), cols_of(from), me.whole());
    let mid = mid_flows(cols, looks, read_flows(me, cols, asks, may));
    let all = sets(set);
    let terms = set.map_values(|one: (String, Term)| one.1);
    let values = |g: Ground, row: Record| written_values(cols, looks, row);
    let made = last_made(cols, looks, all);
    assert(are_columns(looks, all));
    assert forall|w: World, here: Scope, i: int|
        has_plans(w, names(me)) && is_row(ground(w), whole, cols, here.row) && is_among(
            mid,
            ground(w),
            cols,
            here.row,
        ) && 0 <= i < terms.len() implies #[trigger] worth(
        w,
        terms[i],
        here,
        values(ground(w), here.row)[i],
    ) by {
        assert(set[i].0@ == column_of(looks.into[i]));
        assert(stands_on(me, pin, w, here));
        assert(is_written(me, pin, set[i].1, looks, i));
    }
    assert forall|g: Ground, row: Record| #[trigger]
        made(g, row) == super::mapped::made_row(row, all, None, dropped(looks), values(g, row)) by {
        reveal(last_row);
    }
    lemma_maps_made(me, half, to, mid, terms, all, None, dropped(looks), values, made);
}

/// Each row that is made is a row of the columns that are said.
#[verifier::spinoff_prover]
proof fn lemma_last_rows(
    me: Lowering,
    from: Table,
    half: Table,
    to: Table,
    asks: Lookup,
    set: Seq<(Text, formal::Json)>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        cols_of(half) == cols_of(from),
        cols_of(to) == texts_after(cols_of(from), looks_of(asks).into),
        are_columns(looks_of(asks), set),
    ensures
        forall|g: Ground, row: Record|
            is_given(
                me,
                half,
                mid_flows(cols_of(from), looks_of(asks), read_flows(me, cols_of(from), asks, may)),
                g,
                row,
            ) ==> is_row(
                g,
                me.whole(),
                cols_of(to),
                #[trigger] last_made(cols_of(from), looks_of(asks), set)(g, row),
            ),
{
    hide(is_look_row);
    hide(mid_row);
    hide(last_row);
    hide(is_row);
    hide(texts_after);
    lemma_run_answers(me);
    let cols = cols_of(from);
    let mid = mid_flows(cols, looks_of(asks), read_flows(me, cols, asks, may));
    assert forall|g: Ground, row: Record| is_given(me, half, mid, g, row) implies is_row(
        g,
        me.whole(),
        cols_of(to),
        #[trigger] last_made(cols, looks_of(asks), set)(g, row),
    ) by {
        let base = lemma_among_mid(me, cols, asks, may, g, row);
        lemma_last_row(g, me, cols, asks, set, base);
    }
}

/// The fields are written, and the columns of the module's own go.
#[verifier::spinoff_prover]
proof fn lemma_last_flow(
    me: Lowering,
    from: Table,
    pin: Table,
    half: Table,
    to: Table,
    asks: Lookup,
    params: Seq<(String, Term)>,
    inner: Plan,
    set: Seq<(String, Term)>,
    may: spec_fn(Ground, Flow) -> bool,
    more: spec_fn(Ground, Flow) -> bool,
)
    requires
        me.elements() == Map::<Text, Text>::empty(),
        brings(me, from, pin, half, asks, params, inner, set, to),
        flows(
            me,
            half,
            mid_flows(cols_of(from), looks_of(asks), read_flows(me, cols_of(from), asks, may)),
        ),
        forall|g: Ground, f: Flow| #[trigger]
            mid_flows(cols_of(from), looks_of(asks), read_flows(me, cols_of(from), asks, may))(g, f)
                && f.cols == cols_of(from) && is_run(me, g) && rows_in(g, me.whole(), f) ==> more(
                g,
                made_flow(g, last_made(cols_of(from), looks_of(asks), sets(set)), cols_of(to), f),
            ),
    ensures
        flows(me, to, more),
{
    hide(mid_flows);
    hide(last_made);
    hide(lookup_said);
    hide(lookup_in_reach);
    let (looks, cols) = (looks_of(asks), cols_of(from));
    let mid = mid_flows(cols, looks, read_flows(me, cols, asks, may));
    let made = last_made(cols, looks, sets(set));
    lemma_last_mapped(me, from, pin, half, to, asks, params, inner, set, may);
    lemma_last_rows(me, from, half, to, asks, sets(set), may);
    if let Running::By(keys) = half.order {
        lemma_keys_kept(me, from, pin, half, to, asks, params, inner, set, may, keys);
    }
    lemma_mapped_flow(me, half, to, made, mid, more);
}

/// A column that the stage does not change stays.
#[verifier::spinoff_prover]
proof fn lemma_key_kept(
    me: Lowering,
    g: Ground,
    cols: Layout,
    asks: Lookup,
    set: Seq<(Text, formal::Json)>,
    base: Record,
    n: Text,
)
    requires
        is_look_row(g, me, cols, asks, base),
        are_columns(looks_of(asks), set),
        !lost_by(looks_of(asks)).contains(n),
    ensures
        cell(last_row(cols, looks_of(asks), set, mid_row(g, cols, looks_of(asks), base)), n)
            == cell(mid_row(g, cols, looks_of(asks), base), n),
{
    let of = looks_of(asks);
    let lost = lost_by(of);
    let mid = mid_row(g, cols, of, base);
    super::looked_said::lemma_last_cells(g, me, cols, asks, set, base);
    lemma_mid_row(g, me, cols, asks, base);
    assert forall|i: int| 0 <= i < of.into.len() implies column_of(#[trigger] of.into[i]) != n by {
        assert(lost[i] == column_of(of.into[i]));
    }
    assert forall|k: int| 0 <= k < of.gives.len() implies #[trigger] hidden_name(k) != n by {
        assert(lost[of.into.len() + k] == hidden_name(k));
    }
}

/// The row with the fields written, of each row.
spec fn last_made(cols: Layout, of: Looks, set: Seq<(Text, formal::Json)>) -> spec_fn(
    Ground,
    Record,
) -> Record {
    |g: Ground, row: Record| last_row(cols, of, set, row)
}

/// The keys of the order name columns that stay as the fields are written.
#[verifier::spinoff_prover]
proof fn lemma_keys_kept(
    me: Lowering,
    from: Table,
    pin: Table,
    half: Table,
    to: Table,
    asks: Lookup,
    params: Seq<(String, Term)>,
    inner: Plan,
    set: Seq<(String, Term)>,
    may: spec_fn(Ground, Flow) -> bool,
    keys: Vec<(Term, bool)>,
)
    requires
        brings(me, from, pin, half, asks, params, inner, set, to),
        half.order == Running::By(keys),
    ensures
        forall|g: Ground, row: Record, k: int, n: Text|
            is_given(
                me,
                half,
                mid_flows(cols_of(from), looks_of(asks), read_flows(me, cols_of(from), asks, may)),
                g,
                row,
            ) && 0 <= k < keys@.len() && names_field((#[trigger] keys@[k]).0.formal(), n)
                ==> column_at(
                Value::Map(#[trigger] last_made(cols_of(from), looks_of(asks), sets(set))(g, row)),
                n,
            ) == #[trigger] column_at(Value::Map(row), n),
{
    hide(is_look_row);
    hide(mid_row);
    hide(last_row);
    lemma_run_answers(me);
    let (looks, cols) = (looks_of(asks), cols_of(from));
    let mid = mid_flows(cols, looks, read_flows(me, cols, asks, may));
    let all = sets(set);
    let made = last_made(cols, looks, all);
    assert(are_columns(looks, all));
    lemma_keys_apart(from, pin, looks);
    assert forall|g: Ground, row: Record, k: int, n: Text|
        is_given(me, half, mid, g, row) && 0 <= k < keys@.len() && names_field(
            (#[trigger] keys@[k]).0.formal(),
            n,
        ) implies column_at(Value::Map(#[trigger] made(g, row)), n) == #[trigger] column_at(
        Value::Map(row),
        n,
    ) by {
        assert(!lost_by(looks).contains(n));
        let base = lemma_among_mid(me, cols, asks, may, g, row);
        lemma_last_row(g, me, cols, asks, all, base);
        lemma_key_kept(me, g, cols, asks, all, base, n);
        lemma_reads_itself(row, n);
        lemma_reads_itself(last_row(cols, looks, all, row), n);
    }
}

/// What each row gets after a table that is allowed is what the meaning allows of it.
#[verifier::spinoff_prover]
proof fn lemma_given_rows(
    me: Lowering,
    after: Layout,
    asks: Lookup,
    set: Seq<(Text, formal::Json)>,
    may: spec_fn(Ground, Flow) -> bool,
    cols: Layout,
    g: Ground,
    f: Flow,
) -> (was: Flow)
    requires
        are_columns(looks_of(asks), set),
        after == texts_after(cols, looks_of(asks).into),
        mid_flows(cols, looks_of(asks), read_flows(me, cols, asks, may))(g, f),
        as_splunk(g),
    ensures
        ({
            let r = made_flow(g, last_made(cols, looks_of(asks), set), after, f);
            &&& may(g, was)
            &&& was.cols == cols
            &&& r.rows.len() == was.rows.len()
            &&& rows_in(g, me.whole(), r)
            &&& forall|i: int|
                0 <= i < was.rows.len() ==> looked_up(
                    asks_of(g, me.whole()),
                    cols,
                    asks,
                    #[trigger] was.rows[i],
                    after,
                    r.rows[i],
                )
        }),
{
    hide(is_look_row);
    hide(mid_row);
    hide(looked_up);
    hide(last_row);
    let (looks, whole) = (looks_of(asks), me.whole());
    let some = read_flows(me, cols, asks, may);
    let made = last_made(cols, looks, set);
    let r = made_flow(g, made, after, f);
    let base = choose|base: Flow| #[trigger]
        some(g, base) && base.cols == cols && f.cols == cols && f.rows.len() == base.rows.len()
            && forall|i: int|
            0 <= i < f.rows.len() ==> #[trigger] f.rows[i] == mid_row(g, cols, looks, base.rows[i]);
    let was = choose|was: Flow| #[trigger]
        may(g, was) && flow_alike(base, was) && (base.cols == cols && as_splunk(g) ==> forall|
            i: int,
        |
            0 <= i < base.rows.len() ==> is_look_row(g, me, cols, asks, #[trigger] base.rows[i])
                && is_look_row(g, me, cols, asks, was.rows[i]));
    let s = asks_of(g, whole);
    assert forall|i: int| 0 <= i < was.rows.len() implies looked_up(
        s,
        cols,
        asks,
        #[trigger] was.rows[i],
        after,
        r.rows[i],
    ) by {
        assert(is_look_row(g, me, cols, asks, base.rows[i]));
        assert(row_alike(base.rows[i], was.rows[i]));
        assert(f.rows[i] == mid_row(g, cols, looks, base.rows[i]));
        assert(r.rows[i] == last_row(cols, looks, set, f.rows[i]));
        lemma_looked_up(g, me, cols, asks, set, base.rows[i], was.rows[i], after);
    }
    assert(rows_in(g, whole, r)) by {
        assert forall|i: int| 0 <= i < r.rows.len() implies is_row(
            g,
            whole,
            after,
            #[trigger] r.rows[i],
        ) by {
            assert(is_look_row(g, me, cols, asks, base.rows[i]));
            assert(f.rows[i] == mid_row(g, cols, looks, base.rows[i]));
            lemma_last_row(g, me, cols, asks, set, base.rows[i]);
        }
    }
    was
}

/// What the command gives after a table that is allowed.
#[verifier::spinoff_prover]
proof fn lemma_given_flow(
    me: Lowering,
    to: Table,
    of: Stage,
    asks: Lookup,
    first: bool,
    set: Seq<(Text, formal::Json)>,
    may: spec_fn(Ground, Flow) -> bool,
    cols: Layout,
    g: Ground,
    f: Flow,
)
    requires
        of.does == Does::Lookup(Some(asks)),
        options_in(of, seq!["local"@, "update"@]),
        lookup_said(cols, asks),
        are_columns(looks_of(asks), set),
        cols_of(to) == texts_after(cols, looks_of(asks).into),
        mid_flows(cols, looks_of(asks), read_flows(me, cols, asks, may))(g, f),
        as_splunk(g),
    ensures
        given(me.whole(), of, first, may)(
            g,
            made_flow(g, last_made(cols, looks_of(asks), set), cols_of(to), f),
        ),
{
    hide(command);
    let r = made_flow(g, last_made(cols, looks_of(asks), set), cols_of(to), f);
    let was = lemma_given_rows(me, cols_of(to), asks, set, may, cols, g, f);
    lemma_lookup_command(g, me.whole(), of, asks, first, was, r);
    assert(may(g, was) && command(asks_of(g, me.whole()), of, first, was, r));
}

/// What the meaning says of the command.
#[verifier::spinoff_prover]
proof fn lemma_lookup_command(
    g: Ground,
    whole: super::held::Whole,
    of: Stage,
    asks: Lookup,
    first: bool,
    before: Flow,
    after: Flow,
)
    requires
        of.does == Does::Lookup(Some(asks)),
        options_in(of, seq!["local"@, "update"@]),
        lookup_said(before.cols, asks),
        after.cols == texts_after(before.cols, looks_of(asks).into),
        after.rows.len() == before.rows.len(),
        rows_in(g, whole, after),
        forall|i: int|
            0 <= i < before.rows.len() ==> looked_up(
                asks_of(g, whole),
                before.cols,
                asks,
                #[trigger] before.rows[i],
                after.cols,
                after.rows[i],
            ),
    ensures
        command(asks_of(g, whole), of, first, before, after),
{
    hide(looked_up);
    let into = looks_of(asks).into;
    let names = asks.outputs@.map_values(|p: (String, String)| pair(p).1);
    assert(names =~= into);
    lemma_texts_after(before.cols, into);
    assert forall|n: Text| #[trigger]
        into.contains(n) implies super::meaning::stages::statistics::honest(
        super::table::any_text(),
        false,
        known_of(before.cols, n).evaluated,
        after.rows,
        column_of(n),
    ) by {
        assert forall|i: int| 0 <= i < after.rows.len() implies super::meaning::can_hold(
            super::table::any_text(),
            super::meaning::stages::rows::at(#[trigger] after.rows[i], column_of(n)),
        ) by {
            assert(is_row(g, whole, after.cols, after.rows[i]));
            let on = on_row(asks_of(g, whole), after.cols, after.rows[i]);
            assert(super::held::laid_out(on));
            assert(after.cols.known.dom().contains(n)) by {
                let k = choose|k: int| 0 <= k < into.len() && into[k] == n;
                assert(into.to_set().contains(n));
            }
            assert(on.cols.known.contains_key(n));
            assert(after.cols.known[n] == super::table::any_text());
        }
    }
    assert(super::meaning::stages::joined::lookup_command(
        asks_of(g, whole),
        of,
        match of.does {
            Does::Lookup(l) => l,
            _ => None,
        },
        first,
        before,
        after,
    ));
}

} // verus!
