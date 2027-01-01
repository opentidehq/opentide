//! `table` and `fields`: each row with some of its columns.
//!
//! What is proved: [`kept`] gives a table whose columns and rows are what the meaning's
//! `table_command` and `fields_command` say, patterns with `*` included. What the rows run by
//! stays: a key that a column gives which goes is kept under a name of the module's own
//! ([`pinned`](super::pins::pinned)).
//!
//! Left out of what is said, by name ([`told_columns`]):
//! - `table` of `_time` while that is the event's own: the module writes a column `_time`, and the
//!   meaning leaves the time where it stands. But for `table *`, which changes nothing;
//! - a pattern that begins with `*` and has a `$` in it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{fits_name, names_it};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column as column_at, one, own as is_own};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Lowering;
use super::Made;
#[cfg(verus_keep_ghost)]
use super::cells::{
    cell, is_plain_row, lemma_column_of, lemma_left_row, lemma_one_twice, lemma_put,
    lemma_reads_itself, lemma_same_row, lemma_time_names,
};
use super::columns::Columns;
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::expression::as_splunk_holds;
#[cfg(verus_keep_ghost)]
use super::flows::{
    asks_of, cols_of, flows, goes_on, is_among, is_given, is_row, is_run, lemma_goes_on_itself,
    lemma_mapped_flow, lemma_wider_flow, made_flow, names, names_field, rows_in,
};
#[cfg(verus_keep_ghost)]
use super::held::{Whole, is_flat, laid_out};
#[cfg(verus_keep_ghost)]
use super::mapped::{
    lemma_made_row, lemma_maps_dropping, lemma_maps_keeping, lemma_maps_made, made_row, maps,
    no_names, sets, stays,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    self, column_stays, fields_keeps, fields_layout, internal, kept_columns, known_kept,
    known_listed, listed_name, put as put_in_row, same_row, same_rows, starred, table_layout,
    table_row,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, command, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::terms::name_of;
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Layout, can_hold, column_of, is_arrival, known_of, may_have};
use super::names::{columns_asked, has, is_internal, listed};
#[cfg(verus_keep_ghost)]
use super::names::{
    lemma_every_name, lemma_internal_names, lemma_named_back, lemma_on_columns, lemma_one_text,
    lemma_whole_name, lemma_whole_names, on_columns,
};
#[cfg(verus_keep_ghost)]
use super::pins::{
    field_json, flow_alike, is_read, lemma_pinned_flow, lemma_pinned_keys, loosely, pins,
    row_alike, runs_by_none,
};
use super::pins::{key_names, pinned};
use super::plain::{Does, Stage};
#[cfg(verus_keep_ghost)]
use super::staged::{given, stage_said, told_stage};
#[cfg(verus_keep_ghost)]
use super::stopped::{carries, lemma_carries_placed, lemma_carries_through};
#[cfg(verus_keep_ghost)]
use super::table::Running;
#[cfg(verus_keep_ghost)]
use super::table::reads;
use super::table::{Clock, Column, Kind, Table, read_column};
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
/// What a stage keeps of the names: `table` what it lists, `fields` what the meaning says.
pub(in crate::spl) open spec fn keeps(
    only: bool,
    minus: bool,
    names: Seq<Text>,
    name: Text,
) -> bool {
    if only {
        listed_name(names, name)
    } else {
        fields_keeps(minus, names, name)
    }
}

/// Whether something is said of a `table` (`only`) or a `fields` of these names.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_columns(
    cols: Layout,
    only: bool,
    minus: bool,
    names: Seq<Text>,
) -> bool {
    &&& names.len() > 0
    &&& forall|i: int| 0 <= i < names.len() ==> on_columns(#[trigger] names[i])
    &&& only ==> !minus && (cols.clock is Own && listed_name(names, "_time"@) ==> names.contains(
        "*"@,
    ) && !(cols.closed && cols.arrival))
}

/// The columns after the stage.
pub(in crate::spl) open spec fn kept_layout(
    cols: Layout,
    only: bool,
    minus: bool,
    names: Seq<Text>,
) -> Layout {
    if only {
        table_layout(cols, names)
    } else {
        fields_layout(cols, minus, names)
    }
}

/// Whether `_indextime`, which is the event's own, becomes a column: the rows have no other.
pub(in crate::spl) open spec fn moves(cols: Layout, only: bool, names: Seq<Text>) -> bool {
    &&& only
    &&& is_arrival(cols, "_indextime"@)
    &&& listed_name(names, "_indextime"@)
    &&& !is_arrival(table_layout(cols, names), "_indextime"@)
}

/// Whether a `table` lists `_time` while that is the event's own.
pub(in crate::spl) open spec fn lists_time(cols: Layout, only: bool, names: Seq<Text>) -> bool {
    only && cols.clock is Own && listed_name(names, "_time"@)
}

/// The columns that the module writes: `_indextime`, where it becomes one.
pub(in crate::spl) open spec fn written(moved: bool) -> Seq<(Text, formal::Json)> {
    if moved {
        seq![("_indextime"@, field_json("$arrived"@))]
    } else {
        Seq::empty()
    }
}

/// What is said of the table after the stage: `pin` is the table before, or that with its keys
/// kept, and `keep` and `drop` say which of its columns stay.
pub(in crate::spl) open spec fn kept_by(
    from: Table,
    pin: Table,
    to: Table,
    only: bool,
    minus: bool,
    names: Seq<Text>,
    keep: Option<means::Naming>,
    drop: means::Naming,
    term: Option<Term>,
) -> bool {
    let cols = cols_of(from);
    &&& pins(from, pin) || pin == from
    &&& to.order == pin.order
    &&& moves(cols, only, names) ==> (term matches Some(t) && reads(t, "$arrived"@) && t.formal()
        == field_json("$arrived"@))
    &&& !lists_time(cols, only, names) ==> {
        &&& cols_of(to) == kept_layout(cols, only, minus, names)
        &&& maps(to.plan.formal(), pin.plan.formal(), written(moves(cols, only, names)), keep, drop)
        &&& forall|c: Text| #[trigger]
            stays(keep, drop, c) == keeps(only, minus, names, name_of(c)) || is_own(c)
        &&& cols_of(to).clock is Own ==> stays(keep, drop, "$time"@)
        &&& is_arrival(cols_of(to), "_indextime"@) ==> stays(keep, drop, "$arrived"@)
        &&& pin.order matches Running::By(keys) ==> forall|k: int, n: Text|
            #![trigger names_field(keys@[k].0.formal(), n)]
            0 <= k < keys@.len() && names_field(keys@[k].0.formal(), n) ==> stays(keep, drop, n)
                && !(moves(cols, only, names) && n == "_indextime"@)
    }
}

/// A row after the stage.
pub(in crate::spl) open spec fn row_after(
    cols: Layout,
    only: bool,
    minus: bool,
    names: Seq<Text>,
    row: Record,
) -> Record {
    if only {
        table_row(cols, names, row)
    } else {
        kept_columns(row, |name: Text| fields_keeps(minus, names, name))
    }
}

} // verus!

// ---- The code
/// What a `table` or a `fields` leaves: the names it is given, and whether it lists what stays.
#[verus_verify]
#[derive(Clone, Copy)]
struct Asked<'a> {
    /// Whether it is `table`.
    only: bool,
    /// Whether it lists what goes.
    minus: bool,
    names: &'a [String],
}

verus! {

impl Asked<'_> {
    spec fn stay(self, name: Text) -> bool {
        keeps(self.only, self.minus, texts_of(self.names@), name)
    }
}

} // verus!

#[verus_verify]
impl Asked<'_> {
    /// Whether a name stays.
    #[verus_spec(r => ensures r == self.stay(name@))]
    fn stays(&self, name: &str) -> bool {
        let there = listed(self.names, name);
        if self.only {
            there
        } else if self.minus {
            !there
        } else {
            there || is_internal(name)
        }
    }

    /// Whether every name is one that is read: it has a character, and no `$` stands behind a `*`
    /// that begins it.
    #[verus_spec(r =>
        ensures
            r == (self.names@.len() > 0 && forall|i: int| 0 <= i < self.names@.len() ==> on_columns(#[trigger] texts_of(self.names@)[i])),
    )]
    fn is_read(&self) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.names@.len(),
                forall|k: int| 0 <= k < i ==> on_columns(#[trigger] texts_of(self.names@)[k]),
            decreases self.names@.len() - i,
        ))]
        while i < self.names.len() {
            let all = super::time::characters(&self.names[i]);
            proof! { assert(texts_of(self.names@)[i as int] == all@); }
            if all.is_empty() || all[0] == '*' && super::assigned::has_char(&self.names[i], '$') {
                return false;
            }
            i += 1;
        }
        !self.names.is_empty()
    }

    /// Whether one of the names is `*`.
    #[verus_spec(r => ensures r == texts_of(self.names@).contains("*"@))]
    fn is_all(&self) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.names@.len(),
                forall|k: int| 0 <= k < i ==> #[trigger] texts_of(self.names@)[k] != "*"@,
            decreases self.names@.len() - i,
        ))]
        while i < self.names.len() {
            proof! { assert(texts_of(self.names@)[i as int] == self.names@[i as int]@); }
            if self.names[i].as_str() == "*" {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Whether one of the names has a `*`.
    #[verus_spec(r =>
        ensures
            r == exists|i: int| 0 <= i < texts_of(self.names@).len() && starred(#[trigger] texts_of(self.names@)[i]),
    )]
    fn has_pattern(&self) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.names@.len(),
                forall|k: int| 0 <= k < i ==> !starred(#[trigger] texts_of(self.names@)[k]),
            decreases self.names@.len() - i,
        ))]
        while i < self.names.len() {
            proof! { assert(texts_of(self.names@)[i as int] == self.names@[i as int]@); }
            if super::assigned::has_char(&self.names[i], '*') {
                return true;
            }
            i += 1;
        }
        false
    }

    /// What is known of the columns that stay, as it was.
    #[verus_spec(r =>
        ensures
            forall|name: Text| #[trigger] r.known().contains_key(name) <==> columns.known().contains_key(name) && self.stay(name),
            forall|name: Text| #[trigger] r.known().contains_key(name) ==> r.known()[name] == columns.known()[name],
    )]
    fn left(&self, columns: &Columns) -> Columns {
        let all = columns.names();
        let mut r = Columns::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= all@.len(),
                forall|name: Text| #[trigger] texts_of(all@).contains(name) <==> columns.known().contains_key(name),
                forall|name: Text| #[trigger] r.known().contains_key(name) ==> columns.known().contains_key(name) && self.stay(name) && r.known()[name] == columns.known()[name],
                forall|k: int| 0 <= k < i && self.stay(#[trigger] texts_of(all@)[k]) ==> r.known().contains_key(texts_of(all@)[k]),
            decreases all@.len() - i,
        ))]
        while i < all.len() {
            let name = all[i].as_str();
            proof! {
                assert(texts_of(all@)[i as int] == name@);
                assert(texts_of(all@).contains(name@));
            }
            let there = if self.stays(name) {
                columns.get(name)
            } else {
                None
            };
            if let Some(column) = there {
                r.insert(name, column);
            }
            i += 1;
        }
        proof! {
            assert forall|name: Text| columns.known().contains_key(name) && self.stay(name) implies #[trigger] r.known().contains_key(name) by {
                assert(texts_of(all@).contains(name));
                let k = choose|k: int| 0 <= k < texts_of(all@).len() && texts_of(all@)[k] == name;
                assert(self.stay(texts_of(all@)[k]));
            }
        }
        r
    }

    /// What is known of the names, each as it was.
    #[verus_spec(r =>
        ensures
            forall|name: Text| #[trigger] r.known().contains_key(name) <==> texts_of(self.names@).contains(name),
            forall|name: Text| #[trigger] r.known().contains_key(name) ==> r.known()[name] == known_of(table.layout(Map::empty()), name),
    )]
    fn as_they_were(&self, table: &Table) -> Columns {
        let mut r = Columns::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.names@.len(),
                forall|name: Text| #[trigger] r.known().contains_key(name) ==> texts_of(self.names@).contains(name) && r.known()[name] == known_of(table.layout(Map::empty()), name),
                forall|k: int| 0 <= k < i ==> r.known().contains_key(#[trigger] texts_of(self.names@)[k]),
            decreases self.names@.len() - i,
        ))]
        while i < self.names.len() {
            let name = self.names[i].as_str();
            proof! {
                assert(texts_of(self.names@)[i as int] == name@);
                assert(texts_of(self.names@).contains(name@));
            }
            r.insert(name, table.column(name));
            i += 1;
        }
        r
    }

    /// The table with the columns that stay.
    #[verus_spec(r =>
        requires
            forall|i: int| 0 <= i < self.names@.len() ==> on_columns(#[trigger] texts_of(self.names@)[i]),
            self.only ==> !self.minus,
        ensures
            exists|pin: Table, keep: Option<means::Naming>, drop: means::Naming, term: Option<Term>| #[trigger]
                kept_by(table, pin, r, self.only, self.minus, texts_of(self.names@), keep, drop, term),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of them are its proof")
    )]
    fn of(&self, table: Table) -> Table {
        proof_decl! { let ghost (from, texts) = (table, texts_of(self.names@)); }
        let patterns = self.has_pattern();
        let arrives = table.is_arrival("_indextime");
        let time = matches!(table.clock, Clock::Own);
        // `_indextime` is a column of its own where the rows have no other.
        let moved = self.only && !patterns && arrives && self.stays("_indextime");
        let timed = self.only && time && self.stays("_time");
        let listed = self.known_after(&table, patterns);
        let mut columns = if self.only && !patterns {
            self.as_they_were(&table)
        } else {
            self.left(&table.columns)
        };
        if timed {
            columns.insert("_time", Column::one(Kind::Time));
        }
        let closed = table.closed || self.only && !patterns;
        let clock = if timed {
            Clock::Column
        } else if self.stays("_time") {
            table.clock
        } else {
            Clock::Gone
        };
        let arrival = table.arrival && self.stays("_indextime") && !(self.only && closed);

        let lost = self.lost(&key_names(&table.order), moved);
        let table = pinned(table, lost.as_slice());
        proof_decl! { let ghost (pin, lost) = (table, lost@); }
        let keys = key_names(&table.order);
        let whole = columns_asked(self.names, false);
        let mut like = columns_asked(self.names, true);
        proof_decl! { let ghost (exact, asked, held) = (whole@, like@, keys@); }
        proof_decl! { let ghost mut stay = None::<means::Naming>; }
        proof_decl! { let ghost mut go = no_names(); }
        proof_decl! { let ghost mut term = None::<Term>; }
        let plan = if self.minus {
            let plan = table.plan.dropping(whole, like);
            proof! {
                lemma_maps_dropping(plan.formal(), pin.plan.formal(), Seq::empty(), exact, asked);
                assert(sets(Seq::<(String, Term)>::empty()) =~= Seq::empty());
                go = means::Naming { names: texts_of(exact), like: texts_of(asked) };
            }
            plan
        } else {
            if !self.only {
                like.push("_*".to_owned());
                proof! { assert(texts_of(like@) =~= texts_of(asked).push("_*"@)); }
            }
            let mut set = Vec::new();
            if timed {
                set.push(("_time".to_owned(), read_column("$time")));
            }
            if moved {
                let read = read_column("$arrived");
                proof! { term = Some(read); }
                set.push(("_indextime".to_owned(), read));
            }
            let mut keep = whole;
            if matches!(clock, Clock::Own) {
                proof_decl! { let ghost was = keep@; }
                keep.push("$time".to_owned());
                proof! { lemma_one_text(was, keep@); }
            }
            if arrival {
                proof_decl! { let ghost was = keep@; }
                keep.push("$arrived".to_owned());
                proof! { lemma_one_text(was, keep@); }
            }
            append(&mut keep, &keys);
            proof_decl! { let ghost (wrote, left, patterned) = (set@, keep@, like@); }
            let plan = table.plan.keeping(set, keep, like);
            proof! {
                lemma_maps_keeping(plan.formal(), pin.plan.formal(), wrote, left, patterned);
                stay = Some(means::Naming { names: texts_of(left), like: texts_of(patterned) });
                if !timed {
                    assert(sets(wrote) =~= written(moved));
                }
            }
            plan
        };
        let r = Table {
            plan,
            columns,
            closed,
            clock,
            arrival,
            order: table.order,
            listed,
        };
        proof! {
            let cols = cols_of(from);
            assert(pins(from, pin) || pin == from);
            assert(timed == lists_time(cols, self.only, texts));
            if !timed {
                assert(moved == moves(cols, self.only, texts));
                if self.only && !patterns {
                    lemma_whole_names(texts);
                }
                assert(cols_of(r).known =~= kept_layout(cols, self.only, self.minus, texts).known);
                assert(cols_of(r) == kept_layout(cols, self.only, self.minus, texts));
                lemma_stays(self.names@, self.only, self.minus, exact, asked, stay, go, clock is Own, arrival, texts_of(held));
                lemma_keys_stay(from, pin, self.only, self.minus, texts, moved, texts_of(lost), texts_of(held));
                assert(maps(r.plan.formal(), pin.plan.formal(), written(moved), stay, go));
                assert forall|c: Text| #[trigger] stays(stay, go, c) == keeps(self.only, self.minus, texts, name_of(c)) || is_own(c) by {
                    assert(!texts_of(held).contains(c) || is_own(c) || keeps(self.only, self.minus, texts, name_of(c)));
                }
                if let Running::By(all) = pin.order {
                    assert forall|k: int, n: Text| #![trigger names_field(all@[k].0.formal(), n)]
                        0 <= k < all@.len() && names_field(all@[k].0.formal(), n) implies stays(stay, go, n) && !(moved && n == "_indextime"@) by {
                        assert(texts_of(held).contains(n));
                        assert(!is_own("_indextime"@)) by { reveal_strlit("_indextime"); }
                    }
                }
            }
            assert(kept_by(from, pin, r, self.only, self.minus, texts, stay, go, term));
        }
        r
    }

    /// The names of the columns after it, where it may have others but only such as begin with
    /// `_` and are not named. `_raw` is among them until it is taken away. The time is not: the
    /// table's clock has it.
    // unproved(no-promise): what is known of the names, for the commands that go through all of
    // them, of which no proof reads anything
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    fn known_after(&self, table: &Table, patterns: bool) -> Option<Box<[String]>> {
        if table.closed || self.only && !patterns {
            return None;
        }
        let raw = ["_raw".to_owned()];
        let (known, more) = match &table.listed {
            Some(names) => (&names[..], if self.minus { &[][..] } else { self.names }),
            None if self.minus || patterns => return None,
            None => (self.names, &raw[..]),
        };
        let mut left: Vec<String> = Vec::new();
        for name in known.iter().chain(
            more.iter()
                .filter(|n| n.starts_with('_') && (*n != "_raw" || table.listed.is_none())),
        ) {
            if self.stays(name) && name != "_time" && !name.contains('*') && !left.contains(name) {
                left.push(name.clone());
            }
        }
        Some(left.into_boxed_slice())
    }

    /// The keys that are read of a column that goes, or that is written over.
    #[verus_spec(r =>
        ensures
            forall|c: Text| #[trigger] texts_of(r@).contains(c) <==> texts_of(all@).contains(c) && !is_own(c) && (!self.stay(name_of(c)) || moved && c == "_indextime"@),
    )]
    fn lost(&self, all: &[String], moved: bool) -> Vec<String> {
        let mut r: Vec<String> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= all@.len(),
                forall|c: Text| #[trigger] texts_of(r@).contains(c) ==> texts_of(all@).contains(c) && !is_own(c) && (!self.stay(name_of(c)) || moved && c == "_indextime"@),
                forall|k: int| 0 <= k < i && !is_own(#[trigger] texts_of(all@)[k]) && (!self.stay(name_of(texts_of(all@)[k])) || moved && texts_of(all@)[k] == "_indextime"@)
                    ==> texts_of(r@).contains(texts_of(all@)[k]),
            decreases all@.len() - i,
        ))]
        while i < all.len() {
            proof_decl! { let ghost was = r@; }
            let one = all[i].as_str();
            proof! {
                assert(texts_of(all@)[i as int] == one@);
                assert(texts_of(all@).contains(one@));
            }
            let goes = match searched_name(one) {
                Some(name) => !self.stays(&name) || moved && one == "_indextime",
                None => false,
            };
            if goes {
                r.push(one.to_owned());
            }
            proof! { lemma_one_text(was, r@); }
            i += 1;
        }
        r
    }
}

/// Some names behind others.
#[verus_spec(
    ensures
        forall|c: Text| #[trigger] texts_of(final(into)@).contains(c) <==> texts_of(old(into)@).contains(c) || texts_of(more@).contains(c),
)]
fn append(into: &mut Vec<String>, more: &[String]) {
    proof_decl! { let ghost was = into@; }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= more@.len(),
            forall|c: Text| #[trigger] texts_of(into@).contains(c) ==> texts_of(was).contains(c) || texts_of(more@).contains(c),
            forall|c: Text| #[trigger] texts_of(was).contains(c) ==> texts_of(into@).contains(c),
            forall|k: int| 0 <= k < i ==> texts_of(into@).contains(#[trigger] texts_of(more@)[k]),
        decreases more@.len() - i,
    ))]
    while i < more.len() {
        proof_decl! { let ghost before = into@; }
        if !has(into, &more[i]) {
            into.push(more[i].clone());
        }
        proof! {
            lemma_one_text(before, into@);
            assert(texts_of(more@)[i as int] == more@[i as int]@);
            assert(texts_of(more@).contains(more@[i as int]@));
        }
        i += 1;
    }
}

/// The name in the search of a column, where it is not one of the module's own.
#[verus_spec(r =>
    ensures
        match r {
            Some(name) => !is_own(column@) && name@ == name_of(column@),
            None => is_own(column@),
        },
)]
fn searched_name(column: &str) -> Option<String> {
    let all = super::time::characters(column);
    if all.is_empty() || all[0] != '$' {
        return Some(column.to_owned());
    }
    if all.len() < 2 || all[1] != '$' {
        return None;
    }
    let mut name = String::new();
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= all@.len(),
            all@ == column@,
            name@ == all@.subrange(1, i as int),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        name.push(all[i]);
        proof! { assert(all@.subrange(1, i + 1) =~= all@.subrange(1, i as int).push(all@[i as int])); }
        i += 1;
    }
    proof! { assert(all@.subrange(1, i as int) =~= column@.skip(1)); }
    Some(name)
}

/// `table` and `fields`. Without a name that is read, the table is as it was.
#[verus_spec(r =>
    ensures
        match r {
            Ok(made) => (forall|me: Lowering, first: bool| #[trigger] stage_said(me, table, me, made.table, *of, first))
                && (told_stage(cols_of(table), *of) ==> forall|me: Lowering| #[trigger] carries(me, table, me, made.table)),
            Err(from) => from == table && !(of.does matches Does::Columns(_) && told_stage(cols_of(table), *of)),
        },
)]
pub(super) fn kept(of: &Stage, table: Table) -> Result<Made, Table> {
    let Does::Columns(columns) = &of.does else {
        return Err(table);
    };
    let only = of.name.as_str() == "table";
    if !only && of.name.as_str() != "fields" {
        return Err(table);
    }
    let Some(names) = &columns.names else {
        return Err(table);
    };
    let asked = Asked {
        only,
        minus: columns.minus,
        names: names.as_slice(),
    };
    proof! { reveal(told_columns); }
    // `table -` is no form that Splunk has.
    if !asked.is_read() || only && columns.minus {
        return Err(table);
    }
    if !columns.minus && asked.is_all() && !(only && table.closed && table.arrival) {
        proof! {
            assert forall|me: Lowering, first: bool| (#[trigger] stage_said(me, table, me, table, *of, first)) && carries(me, table, me, table) by {
                lemma_all_kept(me, table, *of, first, only, texts_of(names@));
                lemma_carries_placed(me, table, table);
            }
        }
        return Ok(Made {
            table,
            left_out: Some("`*` keeps every column"),
        });
    }
    proof_decl! { let ghost from = table; }
    let r = asked.of(table);
    proof! {
        assert forall|me: Lowering, first: bool| (#[trigger] stage_said(me, from, me, r, *of, first)) && (told_stage(cols_of(from), *of) ==> carries(me, from, me, r)) by {
            lemma_goes_on_itself(me);
            if told_stage(cols_of(from), *of) {
                lemma_kept(me, from, r, *of, first, only, columns.minus, texts_of(names@));
                let (pin, keep, drop, term) = choose|pin: Table, keep: Option<means::Naming>, drop: means::Naming, term: Option<Term>|
                    #[trigger] kept_by(from, pin, r, only, columns.minus, texts_of(names@), keep, drop, term);
                lemma_carries_through(me, from, pin, me, r);
            }
        }
        if told_stage(cols_of(from), *of) {
            assert forall|me: Lowering| #[trigger] carries(me, from, me, r) by {
                assert(stage_said(me, from, me, r, *of, false));
            }
        }
    }
    Ok(Made {
        table: r,
        left_out: None,
    })
}

verus! {

// ---- Which columns stay
/// The columns that some names ask for, each by itself or by its pattern.
proof fn lemma_asked_columns(names: Seq<String>, whole: Seq<String>, like: Seq<String>, c: Text)
    requires
        forall|i: int| 0 <= i < names.len() ==> on_columns(#[trigger] texts_of(names)[i]),
        forall|x: Text| #[trigger]
            texts_of(whole).contains(x) <==> exists|i: int|
                0 <= i < names.len() && starred(#[trigger] names[i]@) == false && column_of(
                    names[i]@,
                ) == x,
        forall|x: Text| #[trigger]
            texts_of(like).contains(x) <==> exists|i: int|
                0 <= i < names.len() && starred(#[trigger] names[i]@) == true && column_of(
                    names[i]@,
                ) == x,
        !is_own(c),
    ensures
        (texts_of(whole).contains(c) || exists|i: int|
            0 <= i < texts_of(like).len() && fits_name(#[trigger] texts_of(like)[i], c))
            == listed_name(texts_of(names), name_of(c)),
{
    let (n, texts, likes) = (name_of(c), texts_of(names), texts_of(like));
    lemma_named_back(c);
    if texts_of(whole).contains(c) {
        let i = choose|i: int|
            0 <= i < names.len() && starred(#[trigger] names[i]@) == false && column_of(names[i]@)
                == c;
        lemma_column_of(names[i]@, n);
        lemma_whole_name(texts[i], n);
    }
    if exists|i: int| 0 <= i < likes.len() && fits_name(#[trigger] likes[i], c) {
        let j = choose|j: int| 0 <= j < likes.len() && fits_name(#[trigger] likes[j], c);
        assert(likes.contains(likes[j]));
        let i = choose|i: int|
            0 <= i < names.len() && starred(#[trigger] names[i]@) == true && column_of(names[i]@)
                == likes[j];
        assert(texts[i] == names[i]@);
        lemma_on_columns(texts[i], n);
    }
    if listed_name(texts, n) {
        let i = choose|i: int| 0 <= i < texts.len() && fits_name(#[trigger] texts[i], n);
        assert(texts[i] == names[i]@);
        if starred(names[i]@) {
            assert(likes.contains(column_of(names[i]@)));
            let j = choose|j: int| 0 <= j < likes.len() && likes[j] == column_of(names[i]@);
            lemma_on_columns(texts[i], n);
            assert(fits_name(likes[j], c));
        } else {
            lemma_whole_name(texts[i], n);
            assert(texts_of(whole).contains(c));
        }
    }
}

/// What the module lets stay is what the meaning keeps, and those of the module's own that a
/// later stage goes by.
#[verifier::spinoff_prover]
proof fn lemma_stays(
    names: Seq<String>,
    only: bool,
    minus: bool,
    whole: Seq<String>,
    like: Seq<String>,
    keep: Option<means::Naming>,
    drop: means::Naming,
    time: bool,
    arrival: bool,
    keys: Seq<Text>,
)
    requires
        forall|i: int| 0 <= i < names.len() ==> on_columns(#[trigger] texts_of(names)[i]),
        forall|x: Text| #[trigger]
            texts_of(whole).contains(x) <==> exists|i: int|
                0 <= i < names.len() && starred(#[trigger] names[i]@) == false && column_of(
                    names[i]@,
                ) == x,
        forall|x: Text| #[trigger]
            texts_of(like).contains(x) <==> exists|i: int|
                0 <= i < names.len() && starred(#[trigger] names[i]@) == true && column_of(
                    names[i]@,
                ) == x,
        only ==> !minus,
        minus ==> keep is None && drop == (means::Naming {
            names: texts_of(whole),
            like: texts_of(like),
        }),
        !minus ==> drop == no_names() && keep is Some && keep->0.like == (if only {
            texts_of(like)
        } else {
            texts_of(like).push("_*"@)
        }) && forall|c: Text| #[trigger]
            keep->0.names.contains(c) <==> texts_of(whole).contains(c) || time && c == "$time"@
                || arrival && c == "$arrived"@ || keys.contains(c),
    ensures
        forall|c: Text|
            !is_own(c) && (minus || !keys.contains(c)) ==> #[trigger] stays(keep, drop, c) == keeps(
                only,
                minus,
                texts_of(names),
                name_of(c),
            ),
        forall|c: Text| !minus && keys.contains(c) ==> #[trigger] stays(keep, drop, c),
        forall|c: Text| minus && is_own(c) ==> #[trigger] stays(keep, drop, c),
        time ==> stays(keep, drop, "$time"@),
        arrival ==> stays(keep, drop, "$arrived"@),
{
    let (texts, likes) = (texts_of(names), texts_of(like));
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    assert forall|c: Text| !is_own(c) && (minus || !keys.contains(c)) implies #[trigger] stays(
        keep,
        drop,
        c,
    ) == keeps(only, minus, texts, name_of(c)) by {
        lemma_asked_columns(names, whole, like, c);
        lemma_internal_names(c);
        let more = likes.push("_*"@);
        assert(more[likes.len() as int] == "_*"@);
        assert forall|i: int| 0 <= i < likes.len() implies likes[i] == more[i] by {}
        assert((exists|i: int| 0 <= i < more.len() && fits_name(#[trigger] more[i], c)) == ((exists|
            i: int,
        |
            0 <= i < likes.len() && fits_name(#[trigger] likes[i], c)) || fits_name("_*"@, c))) by {
            if exists|i: int| 0 <= i < likes.len() && fits_name(#[trigger] likes[i], c) {
                let i = choose|i: int| 0 <= i < likes.len() && fits_name(#[trigger] likes[i], c);
                assert(fits_name(more[i], c));
            }
            if exists|i: int| 0 <= i < more.len() && fits_name(#[trigger] more[i], c) {
                let i = choose|i: int| 0 <= i < more.len() && fits_name(#[trigger] more[i], c);
                if i < likes.len() {
                    assert(fits_name(likes[i], c));
                }
            }
        }
        assert(internal(c) == internal(name_of(c)));
        assert(is_own("$time"@) && is_own("$arrived"@));
        let asked = exists|i: int| 0 <= i < likes.len() && fits_name(#[trigger] likes[i], c);
        let there = texts_of(whole).contains(c);
        assert((there || asked) == listed_name(texts, name_of(c)));
        if minus {
            assert(drop.like == likes && drop.names == texts_of(whole));
            assert(!is_own(c));
            if asked {
                let i = choose|i: int| 0 <= i < likes.len() && fits_name(#[trigger] likes[i], c);
                assert(fits_name(drop.like[i], c));
            }
            assert(names_it(drop, c) == (there || asked));
        } else {
            assert(keep->0.names.contains(c) == there);
            if only {
                assert(names_it(keep->0, c) == (there || asked));
            } else {
                assert(names_it(keep->0, c) == (there || asked || internal(c)));
            }
            assert(!names_it(drop, c));
        }
    }
    assert forall|c: Text| minus && is_own(c) implies #[trigger] stays(keep, drop, c) by {
        if texts_of(whole).contains(c) {
            let i = choose|i: int|
                0 <= i < names.len() && starred(#[trigger] names[i]@) == false && column_of(
                    names[i]@,
                ) == c;
            lemma_named_back(names[i]@);
        }
    }
}

/// Each column that a key names is one that stays.
proof fn lemma_keys_stay(
    from: Table,
    pin: Table,
    only: bool,
    minus: bool,
    names: Seq<Text>,
    moved: bool,
    lost: Seq<Text>,
    keys: Seq<Text>,
)
    requires
        pins(from, pin) || pin == from && runs_by_none(from.order, lost),
        forall|c: Text| #[trigger]
            keys.contains(c) <==> (pin.order matches Running::By(held) && exists|k: int|
                0 <= k < held@.len() && names_field((#[trigger] held@[k]).0.formal(), c)),
        !pins(from, pin) ==> forall|c: Text| #[trigger]
            lost.contains(c) <==> keys.contains(c) && !is_own(c) && (!keeps(
                only,
                minus,
                names,
                name_of(c),
            ) || moved && c == "_indextime"@),
    ensures
        forall|c: Text| #[trigger]
            keys.contains(c) ==> is_own(c) || keeps(only, minus, names, name_of(c)) && !(moved && c
                == "_indextime"@),
{
    assert forall|c: Text| #[trigger] keys.contains(c) implies is_own(c) || keeps(
        only,
        minus,
        names,
        name_of(c),
    ) && !(moved && c == "_indextime"@) by {
        if let Running::By(held) = pin.order {
            let k = choose|k: int|
                0 <= k < held@.len() && names_field((#[trigger] held@[k]).0.formal(), c);
            if pins(from, pin) {
                lemma_pinned_keys(from, pin);
            } else if lost.contains(c) {
                let i = choose|i: int| 0 <= i < lost.len() && lost[i] == c;
                assert(!names_field(held@[k].0.formal(), lost[i]));
            }
        }
    }
}

// ---- The rows
/// What a stage may do with what is known of the columns, where the names that stay are `stay`.
pub(in crate::spl) open spec fn goes_with(
    cols: Layout,
    after: Layout,
    stay: spec_fn(Text) -> bool,
    moved: bool,
) -> bool {
    &&& cols.elements == Map::<Text, Text>::empty()
    &&& after.elements == cols.elements
    &&& after.clock is Own <==> cols.clock is Own && stay("_time"@)
    &&& is_arrival(after, "_indextime"@) ==> is_arrival(cols, "_indextime"@)
    &&& moved ==> is_arrival(cols, "_indextime"@) && !is_arrival(after, "_indextime"@)
    &&& is_arrival(cols, "_indextime"@) && stay("_indextime"@) ==> is_arrival(after, "_indextime"@)
        || moved
    &&& forall|name: Text| #[trigger]
        after.known.contains_key(name) ==> if cols.known.contains_key(name) {
            after.known[name] == cols.known[name]
        } else {
            after.known[name] == known_of(cols, name) && !(name == "_time"@ && cols.clock is Own)
                && (is_arrival(cols, name) ==> moved)
        }
    &&& moved ==> after.known.contains_key("_indextime"@)
    &&& forall|name: Text|
        !#[trigger] after.known.contains_key(name) ==> !stay(name) || !cols.known.contains_key(name)
    &&& forall|name: Text|
        !#[trigger] may_have(after, name) ==> !stay(name) || !may_have(cols, name)
}

/// What stands in the row after it.
pub(in crate::spl) open spec fn holds_after(
    row: Record,
    r: Record,
    after: Layout,
    stay: spec_fn(Text) -> bool,
    moved: bool,
) -> bool {
    &&& is_plain_row(r)
    &&& forall|c: Text| #[trigger]
        cell(r, c) == cell(r, c) && !is_own(c) && !(moved && c == "_indextime"@) ==> cell(r, c)
            == if stay(name_of(c)) {
            cell(row, c)
        } else {
            Value::Missing
        }
    &&& moved ==> cell(r, "_indextime"@) == one(cell(row, "$arrived"@))
    &&& after.clock is Own ==> cell(r, "$time"@) == cell(row, "$time"@)
    &&& is_arrival(after, "_indextime"@) ==> cell(r, "$arrived"@) == cell(row, "$arrived"@)
}

/// The row after it is one that an expression may be asked of.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_row_after(
    g: Ground,
    of: Whole,
    cols: Layout,
    after: Layout,
    stay: spec_fn(Text) -> bool,
    moved: bool,
    row: Record,
    r: Record,
)
    requires
        is_row(g, of, cols, row),
        goes_with(cols, after, stay, moved),
        holds_after(row, r, after, stay, moved),
    ensures
        is_row(g, of, after, r),
{
    let (x, y) = (on_row(asks_of(g, of), cols, row), on_row(asks_of(g, of), after, r));
    lemma_time_names();
    assert(cell(r, "_time"@) == cell(r, "_time"@) && cell(r, "_indextime"@) == cell(
        r,
        "_indextime"@,
    ));
    lemma_named_back("_time"@);
    lemma_named_back("_indextime"@);
    assert forall|n: Text| #[trigger]
        meaning::read(y, n) == one(cell(r, n)) && is_flat(meaning::read(y, n)) by {
        lemma_reads_itself(r, n);
    }
    assert forall|n: Text| #[trigger] meaning::read(x, n) == one(cell(row, n)) by {
        lemma_reads_itself(row, n);
    }
    assert(moved ==> meaning::read(y, "_indextime"@) == meaning::read(x, "$arrived"@)) by {
        lemma_one_twice(cell(row, "$arrived"@));
    }
    // What stands under a name of the search.
    assert forall|n: Text| #[trigger]
        column_of(n) == column_of(n) && !(moved && n == "_indextime"@) implies meaning::read(
        y,
        column_of(n),
    ) == if stay(n) {
        meaning::read(x, column_of(n))
    } else {
        Value::Missing
    } by {
        lemma_named_back(n);
        lemma_column_of(n, "_indextime"@);
    }
    assert forall|n: Text| as_splunk_holds(#[trigger] meaning::field(y, n)) by {
        assert(as_splunk_holds(meaning::field(x, n)));
        lemma_column_of(n, n);
    }
    assert(laid_out(y)) by {
        assert forall|n: Text| #[trigger] after.known.contains_key(n) implies can_hold(
            after.known[n],
            meaning::read(y, column_of(n)),
        ) by {
            lemma_column_of(n, n);
            if moved && n == "_indextime"@ {
                assert(meaning::read(y, column_of(n)) == meaning::read(x, "$arrived"@));
            } else if stay(n) {
                if cols.known.contains_key(n) {
                    assert(can_hold(cols.known[n], meaning::read(x, column_of(n))));
                }
            }
        }
        assert forall|n: Text| !#[trigger] may_have(after, n) implies meaning::read(
            y,
            column_of(n),
        ) is Missing by {
            lemma_column_of(n, n);
            if stay(n) {
                assert(!may_have(cols, n));
            }
        }
        assert forall|n: Text| !after.known.contains_key(n) implies can_hold(
            Column { kind: Kind::Text, list: true, evaluated: false },
            #[trigger] meaning::read(y, column_of(n)),
        ) by {
            lemma_column_of(n, n);
            if stay(n) {
                assert(!cols.known.contains_key(n));
            }
        }
        assert(after.clock is Own ==> meaning::read(y, "$time"@) == meaning::read(x, "$time"@));
        assert(is_arrival(after, "_indextime"@) ==> meaning::read(y, "$arrived"@) == meaning::read(
            x,
            "$arrived"@,
        ));
    }
}

/// The columns that the meaning gives go with what stays.
#[verifier::spinoff_prover]
proof fn lemma_goes_with(cols: Layout, only: bool, minus: bool, names: Seq<Text>)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        !lists_time(cols, only, names),
    ensures
        goes_with(
            cols,
            kept_layout(cols, only, minus, names),
            |name: Text| keeps(only, minus, names, name),
            moves(cols, only, names),
        ),
{
    let after = kept_layout(cols, only, minus, names);
    let stay = |name: Text| keeps(only, minus, names, name);
    let moved = moves(cols, only, names);
    let patterns = exists|i: int| 0 <= i < names.len() && starred(#[trigger] names[i]);
    reveal_strlit("_indextime");
    reveal_strlit("_time");
    if only && !patterns {
        lemma_whole_names(names);
    }
    assert forall|name: Text| #[trigger]
        after.known.contains_key(name) implies if cols.known.contains_key(name) {
        after.known[name] == cols.known[name]
    } else {
        after.known[name] == known_of(cols, name) && !(name == "_time"@ && cols.clock is Own) && (
        is_arrival(cols, name) ==> moved)
    } by {}
}

/// The row that the meaning gives is the same to a search.
#[verifier::spinoff_prover]
proof fn lemma_same_after(
    cols: Layout,
    only: bool,
    minus: bool,
    names: Seq<Text>,
    was: Record,
    row: Record,
    r: Record,
)
    requires
        row_alike(row, was),
        !lists_time(cols, only, names),
        holds_after(
            row,
            r,
            kept_layout(cols, only, minus, names),
            |name: Text| keeps(only, minus, names, name),
            moves(cols, only, names),
        ),
    ensures
        same_row(
            kept_layout(cols, only, minus, names),
            r,
            row_after(cols, only, minus, names, was),
        ),
{
    let after = kept_layout(cols, only, minus, names);
    let moved = moves(cols, only, names);
    let meant = |name: Text| keeps(only, minus, names, name);
    let one_kept = |c: (Text, Value)| is_own(c.0) || meant(name_of(c.0));
    let left = was.filter(one_kept);
    lemma_left_row(was, one_kept);
    super::cells::lemma_filters_agree(was);
    let out = row_after(cols, only, minus, names, was);
    let base = if only {
        kept_columns(was, |name: Text| listed_name(names, name))
    } else {
        kept_columns(was, |name: Text| fields_keeps(minus, names, name))
    };
    assert(base == left);
    assert(is_own("$time"@) && is_own("$arrived"@) && !is_own("_indextime"@)) by {
        reveal_strlit("$time");
        reveal_strlit("$arrived");
        reveal_strlit("_indextime");
    }
    assert(is_read("$time"@) && is_read("$arrived"@));
    let v = rows::at(was, "$arrived"@);
    lemma_reads_itself(was, "$arrived"@);
    lemma_one_twice(cell(was, "$arrived"@));
    if moved {
        lemma_put(left, "_indextime"@, v);
        assert(out == put_in_row(left, "_indextime"@, v));
    }
    assert forall|n: Text| !is_own(n) implies #[trigger] cell(r, n) == cell(out, n) by {
        assert(is_read(n));
        assert(cell(row, n) == cell(was, n));
        assert(cell(left, n) == if one_kept((n, Value::Missing)) {
            cell(was, n)
        } else {
            Value::Missing
        });
    }
    assert(cell(left, "$time"@) == cell(was, "$time"@));
    assert(cell(left, "$arrived"@) == cell(was, "$arrived"@));
    lemma_same_row(after, r, out);
}

// ---- The table
/// The stage has done what it promises.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_kept(
    me: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    first: bool,
    only: bool,
    minus: bool,
    names: Seq<Text>,
)
    requires
        exists|pin: Table, keep: Option<means::Naming>, drop: means::Naming, term: Option<Term>|
         #[trigger]
            kept_by(from, pin, to, only, minus, names, keep, drop, term),
        is_columns(of, only, minus, names),
        !lists_time(cols_of(from), only, names),
    ensures
        stage_said(me, from, me, to, of, first),
{
    lemma_goes_on_itself(me);
    assert("table"@ != "fields"@) by {
        reveal_strlit("table");
        reveal_strlit("fields");
        assert("table"@.len() == 5 && "fields"@.len() == 6);
    }
    let (pin, keep, drop, term) = choose|
        pin: Table,
        keep: Option<means::Naming>,
        drop: means::Naming,
        term: Option<Term>,
    | #[trigger]
        kept_by(from, pin, to, only, minus, names, keep, drop, term);
    if told_stage(cols_of(from), of) {
        assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(me, from, may) implies flows(me, to, given(me.whole(), of, first, may)) by {
            lemma_kept_flow(
                me,
                from,
                pin,
                to,
                of,
                first,
                only,
                minus,
                names,
                keep,
                drop,
                term,
                may,
            );
        }
    }
}

/// Whether a stage is a `table` or a `fields` of these names.
pub(in crate::spl) open spec fn is_columns(
    of: Stage,
    only: bool,
    minus: bool,
    names: Seq<Text>,
) -> bool {
    &&& of.does matches Does::Columns(columns) && columns.minus == minus && (
    columns.names matches Some(all) && texts_of(all@) == names)
    &&& of.name@ == if only {
        "table"@
    } else {
        "fields"@
    }
    &&& names.len() > 0
    &&& only ==> !minus
}

#[verifier::spinoff_prover]
proof fn lemma_kept_flow(
    me: Lowering,
    from: Table,
    pin: Table,
    to: Table,
    of: Stage,
    first: bool,
    only: bool,
    minus: bool,
    names: Seq<Text>,
    keep: Option<means::Naming>,
    drop: means::Naming,
    term: Option<Term>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        kept_by(from, pin, to, only, minus, names, keep, drop, term),
        is_columns(of, only, minus, names),
        !lists_time(cols_of(from), only, names),
    ensures
        flows(me, to, given(me.whole(), of, first, may)),
{
    hide(kept_layout);
    hide(moves);
    hide(keeps);
    hide(row_after);
    hide(command);
    let (whole, cols, after) = (me.whole(), cols_of(from), cols_of(to));
    let some = loosely(may);
    let moved = moves(cols, only, names);
    let stay = |name: Text| keeps(only, minus, names, name);
    assert(cols.elements == Map::<Text, Text>::empty()) by {
        reveal(flows);
    }
    assert(flows(me, pin, some)) by {
        if pins(from, pin) {
            lemma_pinned_flow(me, from, pin, may);
        } else {
            assert forall|g: Ground, f: Flow| #[trigger]
                may(g, f) && rows_in(g, whole, f) implies some(g, f) by {
                assert(flow_alike(f, f));
            }
            lemma_wider_flow(me, pin, may, some);
        }
    }
    assert(cols_of(pin) == cols);
    let set = written(moved);
    let terms = if moved {
        seq![term->0]
    } else {
        Seq::empty()
    };
    let values = |g: Ground, row: Record|
        if moved {
            seq![one(cell(row, "$arrived"@))]
        } else {
            Seq::<Value>::empty()
        };
    let made = |g: Ground, row: Record| made_row(row, set, keep, drop, values(g, row));
    assert forall|w: World, here: Scope, i: int|
        has_plans(w, super::flows::names(me)) && is_row(ground(w), whole, cols, here.row)
            && is_among(some, ground(w), cols, here.row) && 0 <= i
            < terms.len() implies #[trigger] worth(
        w,
        terms[i],
        here,
        values(ground(w), here.row)[i],
    ) by {
        lemma_reads_itself(here.row, "$arrived"@);
        assert(worth(w, term->0, here, one(column_at(Value::Map(here.row), "$arrived"@))));
    }
    assert(forall|i: int| 0 <= i < set.len() ==> (#[trigger] set[i]).1 == terms[i].formal());
    lemma_maps_made(me, pin, to, some, terms, set, keep, drop, values, made);
    lemma_goes_with(cols, only, minus, names);
    assert forall|row: Record, g: Ground| is_plain_row(row) implies holds_after(
        row,
        #[trigger] made(g, row),
        after,
        stay,
        moved,
    ) by {
        lemma_holds_after(from, pin, to, only, minus, names, keep, drop, term, row, values(g, row));
        assert(values(g, row) =~= if moved {
            seq![one(cell(row, "$arrived"@))]
        } else {
            Seq::<Value>::empty()
        });
    }
    assert forall|g: Ground, row: Record| is_given(me, pin, some, g, row) implies is_row(
        g,
        whole,
        after,
        #[trigger] made(g, row),
    ) by {
        lemma_row_after(g, whole, cols, after, stay, moved, row, made(g, row));
    }
    let more = given(whole, of, first, may);
    assert forall|g: Ground, f: Flow| #[trigger]
        some(g, f) && f.cols == cols && is_run(me, g) && rows_in(g, whole, f) implies more(
        g,
        made_flow(g, made, after, f),
    ) by {
        let was = choose|was: Flow| #[trigger] may(g, was) && flow_alike(f, was);
        let r = made_flow(g, made, after, f);
        assert forall|i: int| 0 <= i < r.rows.len() implies same_row(
            after,
            #[trigger] r.rows[i],
            row_after(cols, only, minus, names, was.rows[i]),
        ) by {
            assert(row_alike(f.rows[i], was.rows[i]));
            assert(r.rows[i] == made(g, f.rows[i]));
            assert(is_row(g, whole, cols, f.rows[i]));
            lemma_same_after(cols, only, minus, names, was.rows[i], f.rows[i], r.rows[i]);
        }
        lemma_columns_command(asks_of(g, whole), of, first, only, minus, names, was, r);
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
            assert(stays(keep, drop, n));
            lemma_holds_after(
                from,
                pin,
                to,
                only,
                minus,
                names,
                keep,
                drop,
                term,
                row,
                values(g, row),
            );
            lemma_reads_itself(row, n);
            lemma_reads_itself(made(g, row), n);
        }
    }
    lemma_mapped_flow(me, pin, to, made, some, more);
}

/// What stands under each name of the row that the `map` makes.
#[verifier::spinoff_prover]
proof fn lemma_holds_after(
    from: Table,
    pin: Table,
    to: Table,
    only: bool,
    minus: bool,
    names: Seq<Text>,
    keep: Option<means::Naming>,
    drop: means::Naming,
    term: Option<Term>,
    row: Record,
    values: Seq<Value>,
)
    requires
        kept_by(from, pin, to, only, minus, names, keep, drop, term),
        !lists_time(cols_of(from), only, names),
        is_plain_row(row),
        moves(cols_of(from), only, names) ==> values == seq![one(cell(row, "$arrived"@))],
    ensures
        holds_after(
            row,
            made_row(row, written(moves(cols_of(from), only, names)), keep, drop, values),
            cols_of(to),
            |name: Text| keeps(only, minus, names, name),
            moves(cols_of(from), only, names),
        ),
        forall|c: Text|
            stays(keep, drop, c) && !(moves(cols_of(from), only, names) && c == "_indextime"@)
                ==> #[trigger] cell(
                made_row(row, written(moves(cols_of(from), only, names)), keep, drop, values),
                c,
            ) == cell(row, c),
{
    hide(kept_layout);
    hide(keeps);
    hide(moves);
    let moved = moves(cols_of(from), only, names);
    let set = written(moved);
    let r = made_row(row, set, keep, drop, values);
    lemma_reads_itself(row, "$arrived"@);
    lemma_one_twice(cell(row, "$arrived"@));
    lemma_made_row(row, set, keep, drop, values);
    assert("_indextime"@ != "$time"@ && "_indextime"@ != "$arrived"@) by {
        reveal_strlit("$time");
        reveal_strlit("$arrived");
        reveal_strlit("_indextime");
    }
    if moved {
        assert(set[0].0 == "_indextime"@);
        assert(values[0] == one(cell(row, "$arrived"@)));
    }
    assert forall|c: Text| !(moved && c == "_indextime"@) implies #[trigger] cell(r, c) == if stays(
        keep,
        drop,
        c,
    ) {
        cell(row, c)
    } else {
        Value::Missing
    } by {
        assert forall|i: int| 0 <= i < set.len() implies (#[trigger] set[i]).0 != c by {}
    }
}

/// The table after it is one that the meaning's command may give.
#[verifier::spinoff_prover]
proof fn lemma_columns_command(
    s: Searched,
    of: Stage,
    first: bool,
    only: bool,
    minus: bool,
    names: Seq<Text>,
    before: Flow,
    after: Flow,
)
    requires
        is_columns(of, only, minus, names),
        after.cols == kept_layout(before.cols, only, minus, names),
        after.rows.len() == before.rows.len(),
        forall|i: int|
            0 <= i < after.rows.len() ==> same_row(
                after.cols,
                #[trigger] after.rows[i],
                row_after(before.cols, only, minus, names, before.rows[i]),
            ),
    ensures
        command(s, of, first, before, after),
{
    hide(table_layout);
    hide(fields_layout);
    hide(table_row);
    hide(kept_columns);
    hide(same_row);
    assert("table"@ != "fields"@) by {
        reveal_strlit("table");
        reveal_strlit("fields");
        assert("table"@.len() == 5 && "fields"@.len() == 6);
    }
    if let Does::Columns(columns) = of.does {
        assert(rows::texts_of(columns.names->0@) =~= names);
        if only {
            let each = |row: Record| table_row(before.cols, names, row);
            assert(same_rows(after.cols, after.rows, before.rows.map_values(each)));
            assert(rows::table_command(s, of, columns, first, before, after));
        } else {
            let each = |row: Record|
                kept_columns(row, |name: Text| fields_keeps(minus, names, name));
            assert(same_rows(after.cols, after.rows, before.rows.map_values(each)));
            assert(rows::fields_command(s, of, columns, first, before, after));
        }
    }
}

// ---- `*`
/// Where one of the names is `*`, the table is as it was.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_all_kept(
    me: Lowering,
    table: Table,
    of: Stage,
    first: bool,
    only: bool,
    names: Seq<Text>,
)
    requires
        is_columns(of, only, false, names),
        names.contains("*"@),
        !(only && table.closed && table.arrival),
    ensures
        stage_said(me, table, me, table, of, first),
{
    lemma_goes_on_itself(me);
    assert("table"@ != "fields"@) by {
        reveal_strlit("table");
        reveal_strlit("fields");
        assert("table"@.len() == 5 && "fields"@.len() == 6);
    }
    let (whole, cols) = (me.whole(), cols_of(table));
    let i = choose|i: int| 0 <= i < names.len() && names[i] == "*"@;
    assert forall|name: Text| #[trigger] listed_name(names, name) by {
        lemma_every_name(name);
        assert(fits_name(names[i], name));
    }
    assert(starred(names[i])) by {
        reveal_strlit("*");
        assert(names[i][0] == '*');
    }
    let after = kept_layout(cols, only, false, names);
    assert(after.known =~= cols.known);
    assert(after == cols);
    assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
        flows(me, table, may) implies flows(me, table, given(whole, of, first, may)) by {
        let more = given(whole, of, first, may);
        assert forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols && rows_in(g, whole, f) implies more(g, f) by {
            assert forall|i: int| 0 <= i < f.rows.len() implies same_row(
                f.cols,
                #[trigger] f.rows[i],
                row_after(cols, only, false, names, f.rows[i]),
            ) by {
                assert(is_row(g, whole, cols, f.rows[i]));
                lemma_all_stay(cols, only, names, f.rows[i]);
            }
            lemma_columns_command(asks_of(g, whole), of, first, only, false, names, f, f);
        }
        lemma_wider_flow(me, table, may, more);
    }
}

proof fn lemma_all_stay(cols: Layout, only: bool, names: Seq<Text>, row: Record)
    requires
        is_plain_row(row),
        forall|name: Text| #[trigger] listed_name(names, name),
        only ==> table_layout(cols, names) == cols,
    ensures
        same_row(cols, row, row_after(cols, only, false, names, row)),
{
    let all = |c: (Text, Value)| true;
    super::cells::lemma_filters_agree(row);
    lemma_left_row(row, all);
    let base = if only {
        kept_columns(row, |name: Text| listed_name(names, name))
    } else {
        kept_columns(row, |name: Text| fields_keeps(false, names, name))
    };
    assert(base == row.filter(all));
    assert(row_after(cols, only, false, names, row) == base);
    lemma_same_row(cols, row, base);
}

} // verus!
