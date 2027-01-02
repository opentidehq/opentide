//! `top n by e` where nothing of the query reads the order after it: the walk that is proved
//! (#5243). What the proof is said of is in `kql::topped`.
//!
//! Verus: pending #5243
use opentide_core::ByteSpan;
use opentide_core::duration::decimal_of;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Frame, Keys, Term};
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::{has_keys, sorts_of, ways_of};
#[cfg(verus_keep_ghost)]
use crate::kql::ordered::place;
#[cfg(verus_keep_ghost)]
use crate::kql::runs::{By, at, lemma_any_none};
use crate::kql::scalar::Row;
#[cfg(verus_keep_ghost)]
use crate::kql::topped::numbered::{is_numbered, lemma_sort_placed, walks_placed};
#[cfg(verus_keep_ghost)]
use crate::kql::topped::{
    are_named, by_keys, is_keyed, key_name, keys_of, lemma_topped, sets_keys, terms_of,
};
use crate::kql::tree::{Does, Expr, Sort, Stage};
#[cfg(verus_keep_ghost)]
use crate::kql::types::Type;
use crate::kql::types::{Table, order_of};
#[cfg(verus_keep_ghost)]
use crate::made::each;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::aggregate_json;
use crate::words::{Dir, Place};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;

/// The column that holds the key with this number.
#[verus_spec(r =>
    requires
        at < usize::MAX,
    ensures
        r@ == key_name(at as int),
)]
fn order_name(at: usize) -> String {
    let mut name = "order::".to_owned();
    name.push_str(&decimal_of(at as u64 + 1));
    name
}

/// Which way a key goes, and where what has no value comes: first where it goes up, unless the
/// query says.
#[verus_spec(r =>
    ensures
        r == (by.up, match by.nulls_first {
            Some(first) => first,
            None => by.up,
        }),
)]
fn way_of(by: &Sort) -> (bool, bool) {
    let first = match by.nulls_first {
        Some(first) => first,
        None => by.up,
    };
    (by.up, first)
}

/// The keys of a `top`, each with the name of its column: none where one is not written.
#[verus_spec(r =>
    ensures
        match r {
            Some(named) => has_keys(by@) && are_named(named@, by@),
            None => !has_keys(by@),
        },
)]
pub(super) fn keys_named(by: &[Sort]) -> Option<Vec<(String, &Expr)>> {
    let mut named: Vec<(String, &Expr)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= by@.len(),
            are_named(named@, by@.take(i as int)),
        decreases by@.len() - i,
    ))]
    while i < by.len() {
        let Some(of) = &by[i].by else {
            proof! { assert(by@[i as int].by is None); }
            return None;
        };
        proof! {
            assert(by@.take(i + 1)[i as int] == by@[i as int]);
            assert forall|j: int| 0 <= j < i implies by@.take(i + 1)[j] == by@.take(i as int)[j] by {}
        }
        named.push((order_name(i), of));
        i += 1;
    }
    proof! { assert(by@.take(i as int) =~= by@); }
    if named.is_empty() {
        return None;
    }
    proof! {
        assert forall|j: int| 0 <= j < by@.len() implies (#[trigger] by@[j]).by is Some by {
            assert(named@[j].0@ == key_name(j));
        }
    }
    Some(named)
}

/// The order by the columns of the keys.
#[verus_spec(r =>
    ensures
        by_keys(r@, ways_of(by@)),
)]
fn order_by(by: &[Sort]) -> Vec<(String, Dir, Place)> {
    let mut order: Vec<(String, Dir, Place)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= by@.len(),
            by_keys(order@, ways_of(by@.take(i as int))),
        decreases by@.len() - i,
    ))]
    while i < by.len() {
        let way = way_of(&by[i]);
        let dir = if way.0 { Dir::Asc } else { Dir::Desc };
        let place = if way.1 { Place::First } else { Place::Last };
        proof! {
            let (less, more) = (ways_of(by@.take(i as int)), ways_of(by@.take(i + 1)));
            assert forall|j: int| 0 <= j < i implies less[j] == more[j] by {}
            assert(more[i as int] == way);
        }
        order.push((order_name(i), dir, place));
        i += 1;
    }
    proof! { assert(by@.take(i as int) =~= by@); }
    order
}

/// A table with its keys as columns, by which its rows are to be sorted.
#[verus_spec(r =>
    with Ghost(of): Ghost<Seq<Term>>, Ghost(ways): Ghost<Seq<(bool, bool)>>
    requires
        sets_keys(set@, of),
        by_keys(order@, ways),
    ensures
        is_keyed(table, r, of, ways),
)]
fn with_keys(table: Table, set: Vec<(String, Term)>, order: Vec<(String, Dir, Place)>) -> Table {
    let plan = table.plan.map(set);
    Table {
        plan,
        order,
        ..table
    }
}

/// The name of the column that holds the place of a row among the sorted.
#[verus_spec(r =>
    ensures
        r@ == place(),
)]
fn placed_name() -> String {
    "place::1".to_owned()
}

/// A table whose rows have their place by the columns of its order, in a column whose name no
/// query can write.
#[verus_spec(r =>
    ensures
        is_numbered(table, r),
)]
fn numbered(table: Table) -> Table {
    proof_decl! { let ghost input = table.plan.formal(); }
    let number = Aggregate::new(&placed_name(), Agg::RowNumber);
    let order = order_of(&table.order);
    proof_decl! { let ghost by = order; }
    let aggs = vec![number];
    proof_decl! { let ghost one = aggs@; }
    let plan = table.plan.window(Keys::None, order, Frame::All, aggs);
    proof! {
        let ones = seq![aggregate_json(place(), Agg::RowNumber)];
        assert(each(one)->List_0 =~= ones);
        assert(each(Seq::<Term>::empty())->List_0 =~= Seq::empty());
        let nothing = formal::Json::List(Seq::empty());
        let (every, only) = (Frame::All.formal(), formal::Json::List(ones));
        assert(seq![("input"@, input), ("partition"@, nothing)] + Seq::empty() + seq![
            ("order"@, by.formal()),
        ] + seq![("frame"@, every)] + seq![("aggs"@, only)] =~= seq![
            ("input"@, input),
            ("partition"@, nothing),
            ("order"@, by.formal()),
            ("frame"@, every),
            ("aggs"@, only),
        ]);
    }
    Table { plan, ..table }
}

#[verus_verify]
impl Kql<'_> {
    /// The rows of a `sort` whose order something reads, each with its place.
    #[verus_spec(r =>
        requires
            s.is matches Does::Sort(by) && has_keys(by@) && are_named(named@, by@),
        ensures
            r.order@.len() == 1 && r.order@[0].0@ == place() && r.order@[0].1 is Asc,
            forall|none: By| none@.len() == 0 ==> walks_placed(
                *old(self), table, *final(self), #[trigger] at(r, none, true), *s,
            ),
        decreases *s, 5nat,
    )]
    pub(super) fn placed_by(
        &mut self,
        table: Table,
        named: &[(String, &Expr)],
        s: &Stage,
    ) -> Table {
        let Does::Sort(by) = &s.is else {
            proof! { assert(false); }
            return table;
        };
        proof_decl! {
            let ghost was = table;
            let ghost es = keys_of(by@);
            let ghost made: Seq<(Term, Type)>;
        }
        let mut row = Row::of(&table);
        row.windows = Some(Vec::new());
        proof_decl! { let ghost row0 = row; }
        proof! {
            super::less::lemma_key_less(*s);
            assert forall|j: int| 0 <= j < named@.len() implies super::less::is_part(
                *(#[trigger] named@[j]).1,
                *s,
            ) by {
                assert(by@[j].by == Some(*named@[j].1));
            }
            assert forall|j: int| 0 <= j < es.len() implies #[trigger] es[j] == *named@[j].1 by {
                assert(by@[j].by == Some(*named@[j].1));
            }
        }
        proof_with! { Ghost(*s), Ghost(es) => Ghost(made) }
        let (set, _) = self.sets_walked(&mut row, named);
        proof_decl! { let ghost (done, row1) = (*self, row); }
        #[expect(
            clippy::manual_unwrap_or_default,
            reason = "Verus has no specification of `Option::unwrap_or_default`"
        )]
        let windows = match row.windows {
            Some(windows) => windows,
            None => Vec::new(),
        };
        let (table, gone) = Self::widened(table, windows);
        let order = order_by(by);
        proof! {
            assert(sets_keys(set@, terms_of(made))) by {
                assert forall|j: int| 0 <= j < set@.len() implies (#[trigger] set@[j]).0@ == key_name(j)
                    && set@[j].1 == terms_of(made)[j] by {
                    assert(named@[j].0@ == key_name(j));
                }
            }
        }
        proof_with! { Ghost(terms_of(made)), Ghost(ways_of(by@)) }
        let table = with_keys(table, set, order);
        let table = Self::dropped(table, gone);
        proof_decl! { let ghost keyed_by = table; }
        let table = numbered(table);
        proof_decl! { let ghost counted = table; }
        let r = Self::without_order(table);
        proof! {
            assert(sorts_of(*s) == by@);
            lemma_sort_placed(*old(self), row0, done, row1, made, was, keyed_by, counted, r, *s);
        }
        let bare = r;
        let order = vec![(placed_name(), Dir::Asc, Place::First)];
        let r = Table { order, ..bare };
        proof! {
            assert forall|none: By| none@.len() == 0 implies walks_placed(
                *old(self), was, *self, #[trigger] at(r, none, true), *s,
            ) by {
                lemma_any_none(*old(self), was, *self, bare, at(r, none, true), *s);
            }
        }
        r
    }

    /// The first rows by some keys, whose columns go again.
    #[verus_spec(r =>
        requires
            s.is matches crate::kql::tree::Does::Top(n, sorts) && n == (match count {
                Some(e) => Some(*e),
                None => None,
            }) && sorts@ == by@ && has_keys(by@) && are_named(named@, by@),
        ensures
            crate::kql::staged::walks_stage(*old(self), table, *final(self), r, *s),
        decreases *s, 5nat,
    )]
    pub(super) fn topped(
        &mut self,
        table: Table,
        count: Option<&Expr>,
        by: &[Sort],
        named: &[(String, &Expr)],
        s: &Stage,
    ) -> Table {
        let at: ByteSpan = s.at;
        proof_decl! {
            let ghost was = table;
            let ghost es = keys_of(by@);
            let ghost made: Seq<(Term, Type)>;
        }
        let mut row = Row::of(&table);
        row.windows = Some(Vec::new());
        proof_decl! { let ghost row0 = row; }
        proof! {
            super::less::lemma_key_less(*s);
            assert forall|j: int| 0 <= j < named@.len() implies super::less::is_part(
                *(#[trigger] named@[j]).1,
                *s,
            ) by {
                assert(by@[j].by == Some(*named@[j].1));
            }
            assert forall|j: int| 0 <= j < es.len() implies #[trigger] es[j] == *named@[j].1 by {
                assert(by@[j].by == Some(*named@[j].1));
            }
        }
        proof_with! { Ghost(*s), Ghost(es) => Ghost(made) }
        let (set, _) = self.sets_walked(&mut row, named);
        proof_decl! { let ghost (done, row1) = (*self, row); }
        #[expect(
            clippy::manual_unwrap_or_default,
            reason = "Verus has no specification of `Option::unwrap_or_default`"
        )]
        let windows = match row.windows {
            Some(windows) => windows,
            None => Vec::new(),
        };
        let (table, gone) = Self::widened(table, windows);
        let order = order_by(by);
        proof! {
            assert(sets_keys(set@, terms_of(made))) by {
                assert forall|j: int| 0 <= j < set@.len() implies (#[trigger] set@[j]).0@ == key_name(j)
                    && set@[j].1 == terms_of(made)[j] by {
                    assert(named@[j].0@ == key_name(j));
                }
            }
        }
        proof_with! { Ghost(terms_of(made)), Ghost(ways_of(by@)) }
        let table = with_keys(table, set, order);
        let table = Self::dropped(table, gone);
        proof_decl! { let ghost keyed_by = table; }
        let table = self.first(table, count, "top", at);
        proof_decl! { let ghost cut = table; }
        let r = Self::without_order(table);
        proof! {
            assert(sorts_of(*s) == by@);
            lemma_topped(*old(self), row0, done, row1, made, was, keyed_by, *self, cut, r, *s);
        }
        r
    }
}
