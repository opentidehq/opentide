//! `join` of SPL: each row with its partners of a subsearch.
//!
//! What is proved ([`Lowering::partnered`]): where the plan of each of the two tables gives rows
//! that are allowed, the plan of the `join` gives each row of the first with the partners that
//! `join` takes, in their order, and with `left` a row that has none as it was; and what is said
//! of the columns holds of all rows, as the meaning's `join_command` asks for
//! (`paired_said::lemma_join`).
//!
//! That the plan of the subsearch gives rows of the subsearch is a premise here, for the theorem
//! of a whole search to supply. Left out by name:
//!
//! - a subsearch whose rows have lost their order, of which nobody can say which come first;
//! - a subsearch with a list in a column that the search never names, which stays a list
//!   (`flattened::lists_named`), and rows with a field that holds a list of nothing
//!   (`flattened::is_there`);
//! - a column of times beside one of the subsearch that has none ([`times_apart`]): the lowering
//!   makes the times seconds, and no [`Column`] holds both.
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::Lowering;
use super::columns::Columns;
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
use super::flattened::key_place;
#[cfg(verus_keep_ghost)]
use super::flattened::{flat_from, listed_with};
#[cfg(verus_keep_ghost)]
use super::flows::{cols_of, flows};
use super::joined::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::Flow;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::internal;
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, is_arrival, known_of, may_have};
use super::names::is_internal;
#[cfg(verus_keep_ghost)]
use super::paired_said::{is_other_key, joined_from, lemma_paired};
#[cfg(verus_keep_ghost)]
use super::partners::{few_from, is_key};
use super::pins::put;
use super::table::{Column, Kind, Running, Table, read_column};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Keys, Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{each_equal, is_node};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
use crate::words::{Clash, JoinKind, MissingKey};

verus! {

// ---- The columns
/// Whether no column of times stands beside one of the subsearch that has none.
pub(in crate::spl) open spec fn times_apart(a: Layout, b: Layout) -> bool {
    forall|name: Text| #[trigger]
        a.known.contains_key(name) && !internal(name) && a.known[name].kind is Time && may_have(
            b,
            name,
        ) ==> known_of(b, name).kind is Time && !known_of(b, name).list
}

/// What is known of a column of both tables, the second as `flattened` leaves it.
pub(in crate::spl) open spec fn joined_column(a: Layout, r: Layout, name: Text) -> Column {
    let (x, y) = (known_of(a, name), known_of(r, name));
    if internal(name) {
        if x.kind is Str {
            Column { kind: Kind::Text, list: x.list, evaluated: x.evaluated }
        } else {
            x
        }
    } else if !may_have(r, name) {
        x
    } else if !may_have(a, name) {
        y
    } else if x.kind == y.kind {
        Column { kind: x.kind, list: x.list || y.list, evaluated: x.evaluated && y.evaluated }
    } else {
        super::table::any_text()
    }
}

/// Whether this is what is known of the joined table.
pub(in crate::spl) open spec fn is_joint(a: Layout, r: Layout, to: Layout) -> bool {
    &&& to.closed == (a.closed && r.closed)
    &&& to.clock == a.clock
    &&& to.arrival == is_arrival(a, "_indextime"@)
    &&& to.elements == a.elements
    &&& forall|name: Text| #[trigger]
        to.known.contains_key(name) <==> a.known.contains_key(name) || r.known.contains_key(name)
    &&& forall|name: Text| #[trigger]
        to.known.contains_key(name) ==> to.known[name] == joined_column(a, r, name)
}

// ---- The plan
/// Whether a plan pairs the rows of two tables on these fields.
pub(in crate::spl) open spec fn is_pairing(
    me: Lowering,
    left: Table,
    right: Table,
    fields: Seq<Text>,
    how: Asked,
    to: Table,
    on: Seq<(Term, Term)>,
) -> bool {
    &&& is_joint(cols_of(left), cols_of(right), cols_of(to)) && to.order is Unknown
    &&& on.len() == fields.len()
    &&& forall|k: int| 0 <= k < on.len() ==> is_key(me, left, fields[k], (#[trigger] on[k]).0)
    &&& forall|k: int|
        0 <= k < on.len() ==> is_other_key(me, right, fields[k], (#[trigger] on[k]).1)
    &&& is_node(
        to.plan.formal(),
        "join"@,
        seq![
            (
                "kind"@,
                (if how.left {
                    JoinKind::Left
                } else {
                    JoinKind::Inner
                }).formal(),
            ),
            ("left"@, left.plan.formal()),
            ("right"@, right.plan.formal()),
            ("on"@, each_equal(on)),
            ("missing_key"@, MissingKey::Same.formal()),
            ("clash"@, clash_of(how).formal()),
        ],
    )
}

/// Whose value stays.
pub(in crate::spl) open spec fn clash_of(how: Asked) -> Clash {
    if how.over {
        Clash::Right
    } else {
        Clash::Left
    }
}

} // verus!

/// What is known of a column of both.
#[verus_spec(r => ensures r == joined_column(cols_of(*a), cols_of(*b), name@))]
fn joint(a: &Table, b: &Table, name: &str) -> Column {
    let (x, y) = (a.column(name), b.column(name));
    if is_internal(name) {
        return if matches!(x.kind, Kind::Str) {
            Column {
                kind: Kind::Text,
                list: x.list,
                evaluated: x.evaluated,
            }
        } else {
            x
        };
    }
    if !b.may_have(name) {
        return x;
    }
    if !a.may_have(name) {
        return y;
    }
    match (x.kind, y.kind) {
        (Kind::Time, Kind::Time)
        | (Kind::Text, Kind::Text)
        | (Kind::Num, Kind::Num)
        | (Kind::Str, Kind::Str) => Column {
            kind: x.kind,
            list: x.list || y.list,
            evaluated: x.evaluated && y.evaluated,
        },
        _ => Column::TEXT,
    }
}

/// With the columns that one of two tables knows.
#[verus_spec(r =>
    requires
        *of == *a || *of == *b,
    ensures
        forall|name: Text| #[trigger] r.known().contains_key(name) <==> columns.known().contains_key(name) || of.columns.known().contains_key(name),
        forall|name: Text| #[trigger] r.known().contains_key(name) ==> r.known()[name] == if of.columns.known().contains_key(name) { joined_column(cols_of(*a), cols_of(*b), name) } else { columns.known()[name] },
)]
fn with_joint(columns: Columns, of: &Table, a: &Table, b: &Table) -> Columns {
    let mut columns = columns;
    let all = of.columns.names();
    let mut i = 0;
    proof_decl! { let ghost (was, known) = (columns.known(), of.columns.known()); }
    proof! { assert(texts_of(all@.take(0)) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            known == of.columns.known(),
            *of == *a || *of == *b,
            forall|name: Text| #[trigger] texts_of(all@).contains(name) <==> known.contains_key(name),
            forall|name: Text| #[trigger] columns.known().contains_key(name) <==> was.contains_key(name) || texts_of(all@.take(i as int)).contains(name),
            forall|name: Text| #[trigger] columns.known().contains_key(name) ==> columns.known()[name] == if texts_of(all@.take(i as int)).contains(name) { joined_column(cols_of(*a), cols_of(*b), name) } else { was[name] },
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let name = all[i].as_str();
        proof! {
            assert(texts_of(all@)[i as int] == name@);
            assert(texts_of(all@).contains(name@));
            assert(texts_of(all@.take(i + 1)) =~= texts_of(all@.take(i as int)).push(name@));
            super::flattened::lemma_one_more(texts_of(all@.take(i as int)), name@);
        }
        columns.insert(name, joint(a, b, name));
        i += 1;
    }
    proof! {
        assert(all@.take(all@.len() as int) =~= all@);
        assert forall|name: Text| #[trigger] columns.known().contains_key(name) implies texts_of(all@).contains(name) == known.contains_key(name) by {
            assert(texts_of(all@).contains(name) <==> known.contains_key(name));
        }
        assert forall|name: Text| #[trigger] columns.known().contains_key(name) <==> was.contains_key(name) || known.contains_key(name) by {
            assert(texts_of(all@).contains(name) <==> known.contains_key(name));
        }
    }
    columns
}

/// The names that a joined table may have, where they are known of both.
// unproved(no-promise): a table's `listed` only says which columns a later `table *` or `fillnull`
// writes, and nothing is claimed of it.
#[verus_spec]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
fn listed_in_both(a: &Table, b: &Table) -> Option<Box<[String]>> {
    if !a.is_known() || !b.is_known() {
        return None;
    }
    let none: &[String] = &[];
    let names = |of: &Table| {
        let more = of.listed.as_deref().unwrap_or(none).to_vec();
        [of.columns.names().to_vec(), more].concat()
    };
    let mut all = names(a);
    all.extend(names(b).into_iter().filter(|name| !is_internal(name)));
    all.sort();
    all.dedup();
    Some(all.into_boxed_slice())
}

impl Lowering<'_> {
    /// The first table with seconds for each column of times that the subsearch may have with
    /// something else in it.
    #[verus_spec(r =>
        ensures
            times_apart(cols_of(table), cols_of(*other)) ==> r == table,
    )]
    fn seconds_beside(&self, table: Table, other: &Table) -> Table {
        let mut table = table;
        proof_decl! { let ghost was = table; }
        let names = table.columns.again();
        let all = names.names();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= all@.len(),
                forall|name: Text| #[trigger] texts_of(all@).contains(name) <==> cols_of(was).known.contains_key(name),
                times_apart(cols_of(was), cols_of(*other)) ==> table == was,
            decreases all@.len() - i,
        ))]
        while i < all.len() {
            let name = all[i].as_str();
            proof! {
                assert(texts_of(all@)[i as int] == name@);
                assert(texts_of(all@).contains(name@));
            }
            let c = other.column(name);
            let is_time = match table.columns.get(name) {
                Some(mine) => matches!(mine.kind, Kind::Time),
                None => false,
            };
            let apart = !other.may_have(name) || matches!(c.kind, Kind::Time) && !c.list;
            if is_time && !is_internal(name) && !apart {
                let seconds = self.field(name, &table).plain();
                table = put(table, name, seconds, Column::one(Kind::Num));
            }
            i += 1;
        }
        table
    }

    /// The key of a row that `flattened` made.
    #[verus_spec(r => ensures is_other_key(*self, *right, name@, r))]
    fn other_key(&self, name: &str, right: &Table) -> Term {
        if is_internal(name) {
            let r = read_column(key_place(name).as_str());
            proof! { super::paired_said::lemma_read_key(*self, *right, name@, r); }
            r
        } else {
            let r = self.join_key(name, right);
            proof! { super::paired_said::lemma_field_key(*self, *right, name@, r); }
            r
        }
    }

    /// The rows of two tables, those that have the same keys together.
    #[verus_spec(r =>
        requires
            names@.len() > 0,
        ensures
            exists|on: Seq<(Term, Term)>| #[trigger] is_pairing(*self, left, right, texts_of(names@), how, r, on),
    )]
    fn side_by_side(&self, left: Table, right: Table, names: &[String], how: Asked) -> Table {
        let mut on: Vec<(Term, Term)> = Vec::new();
        proof_decl! { let ghost fields = texts_of(names@); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= names@.len(),
                on@.len() == i,
                fields == texts_of(names@),
                forall|k: int| 0 <= k < i ==> is_key(*self, left, fields[k], (#[trigger] on@[k]).0),
                forall|k: int| 0 <= k < i ==> is_other_key(*self, right, fields[k], (#[trigger] on@[k]).1),
            decreases names@.len() - i,
        ))]
        while i < names.len() {
            let name = names[i].as_str();
            proof! { assert(fields[i as int] == name@); }
            on.push((self.join_key(name, &left), self.other_key(name, &right)));
            i += 1;
        }
        let columns = with_joint(Columns::new(), &left, &left, &right);
        let columns = with_joint(columns, &right, &left, &right);
        let listed = listed_in_both(&left, &right);
        let closed = left.closed && right.closed;
        let arrival = left.is_arrival("_indextime");
        let clock = left.clock;
        let kind = if how.left {
            JoinKind::Left
        } else {
            JoinKind::Inner
        };
        let clash = if how.over { Clash::Right } else { Clash::Left };
        proof_decl! { let ghost (first, second, pairs) = (left, right, on@); }
        let plan = Plan::join(kind, left.plan, right.plan, Keys::by(on, MissingKey::Same));
        proof_decl! { let ghost made = plan.formal(); }
        let r = Table {
            plan: plan.clash(clash),
            columns,
            closed,
            clock,
            arrival,
            order: Running::Unknown,
            listed,
        };
        proof! {
            let four = seq![
                ("kind"@, kind.formal()),
                ("left"@, first.plan.formal()),
                ("right"@, second.plan.formal()),
                ("on"@, each_equal(pairs)),
            ];
            let five = four + seq![("missing_key"@, MissingKey::Same.formal())];
            assert(is_node(made, "join"@, five));
            assert(is_node(r.plan.formal(), "join"@, five + seq![("clash"@, clash.formal())]));
            assert(five + seq![("clash"@, clash.formal())] =~= seq![
                ("kind"@, kind.formal()),
                ("left"@, first.plan.formal()),
                ("right"@, second.plan.formal()),
                ("on"@, each_equal(pairs)),
                ("missing_key"@, MissingKey::Same.formal()),
                ("clash"@, clash_of(how).formal()),
            ]);
            assert(is_joint(cols_of(first), cols_of(second), cols_of(r)));
            assert(is_pairing(*self, first, second, fields, how, r, pairs));
        }
        r
    }

    /// `join`: each row of a table with the partners it has among the rows of a subsearch.
    #[verus_spec(r =>
        requires
            names@.len() > 0,
            texts_of(names@).no_duplicates(),
        ensures
            forall|x: spec_fn(Ground, Flow) -> bool, y: spec_fn(Ground, Flow) -> bool|
                #![trigger flows(*self, table, x), flows(*self, inner, y)]
                flows(*self, table, x) && flows(*self, inner, y) && inner.order is By && times_apart(cols_of(table), cols_of(inner))
                    ==> flows(*self, r, joined_from(self.whole(), cols_of(table), cols_of(inner), listed_with(inner, texts_of(later@)), texts_of(names@), how, x, y)),
    )]
    pub(super) fn partnered(
        &self,
        table: Table,
        inner: Table,
        names: &[String],
        later: &[String],
        how: Asked,
    ) -> Table {
        proof_decl! { let ghost (was, sub) = (table, inner); }
        let left = self.seconds_beside(table, &inner);
        let few = self.few(inner, names, how);
        proof_decl! { let ghost mid = few; }
        let right = self.flattened(few, &left, names, later);
        proof_decl! { let ghost (one, two) = (left, right); }
        let r = self.side_by_side(left, right, names, how);
        proof! {
            let (whole, fields) = (self.whole(), texts_of(names@));
            let (a, b) = (cols_of(was), cols_of(sub));
            let listed = listed_with(sub, texts_of(later@));
            assert(listed_with(mid, texts_of(later@)) == listed);
            assert forall|x: spec_fn(Ground, Flow) -> bool, y: spec_fn(Ground, Flow) -> bool|
                #![trigger flows(*self, was, x), flows(*self, sub, y)]
                flows(*self, was, x) && flows(*self, sub, y) && sub.order is By && times_apart(a, b)
                    implies flows(*self, r, joined_from(whole, a, b, listed, fields, how, x, y)) by {
                let kept = few_from(whole, b, fields, how.most as nat, y);
                assert(flows(*self, mid, kept));
                assert(flows(*self, two, flat_from(whole, b, listed, fields, kept)));
                let on = choose|on: Seq<(Term, Term)>| #[trigger] is_pairing(*self, one, two, fields, how, r, on);
                lemma_paired(*self, was, two, r, on, b, listed, fields, how, x, y);
            }
        }
        r
    }
}
