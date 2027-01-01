//! `summarize arg_max(x, *) by a, b`, and `arg_min`: one row of each group, as it is (#5243).
//! What the proof is said of is in `kql::picked`.
//!
//! Verus: proved in #6015

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, From, Keys, Limit, Order, Term};
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::extended::values_in;
#[cfg(verus_keep_ghost)]
use crate::kql::frame::{known, lemma_one_more_term, walks_terms};
#[cfg(verus_keep_ghost)]
use crate::kql::grouped::all_differ;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::found;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::grouped::arg_star;
#[cfg(verus_keep_ghost)]
use crate::kql::picked::{
    column_said, greatest_of, key_column, pick_of, picked_by, picked_columns, picks_rows,
};
use crate::kql::scalar::Row;
use crate::kql::tree::{Argument, Expr, Gives, Item, Says, Stage};
use crate::kql::types::{Columns, Table, Type, type_in};
#[cfg(verus_keep_ghost)]
use crate::made::each;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
use crate::words::{Dir, MissingKey, Place};

verus! {

/// What the row is picked by, as the query writes it.
pub(in crate::kql) open spec fn picked_expr(aggs: Seq<Item>) -> Expr {
    match aggs[0].gives {
        Gives::Unnamed(e) => match e.says {
            Says::Call(c) => match c.args@[0] {
                Argument::Of(x) => x,
                _ => arbitrary(),
            },
            _ => arbitrary(),
        },
        _ => arbitrary(),
    }
}

/// The values that are walked: each key, then the one a row is picked by.
pub(in crate::kql) open spec fn picked_values(keys: Seq<Item>, aggs: Seq<Item>) -> Seq<Expr> {
    values_in(keys).push(picked_expr(aggs))
}

/// Whether the table is closed, its names all differ, each column picked by is in it, and the
/// one compared has a type that Kusto orders: it refuses a `guid`.
pub(in crate::kql) open spec fn can_pick(
    open: bool,
    columns: Seq<(Seq<char>, Type)>,
    by: Seq<Seq<char>>,
) -> bool {
    &&& !open
    &&& all_differ(columns.map_values(|c: (Seq<char>, Type)| c.0))
    &&& forall|i: int| 0 <= i < by.len() ==> found(columns, #[trigger] by[i]) is Some
    &&& found(columns, by.last()) != Some(Type::Str)
    &&& found(columns, by.last()) != Some(Type::Unknown)
    &&& found(columns, by.last()) != Some(Type::Dyn)
    &&& found(columns, by.last()) != Some(Type::Guid)
}

/// Whether a row is the one of a table, with nothing beside its columns.
pub(in crate::kql) open spec fn is_row_of(row: Row, table: Table) -> bool {
    &&& row.columns@ == table.columns@
    &&& row.open == table.open
    &&& row.side is None
    &&& row.windows is None
    &&& row.aggregates is None
    &&& row.search is None
}

/// The order by which a row is picked, as the node says it.
pub(in crate::kql) open spec fn order_said(
    x: Term,
    greatest: bool,
) -> opentide_semantics::json::Json {
    opentide_semantics::json::Json::List(
        seq![
            opentide_semantics::json::Json::Object(
                seq![
                    ("by"@, x.formal()),
                    (
                        "dir"@,
                        (if greatest {
                            Dir::Desc
                        } else {
                            Dir::Asc
                        }).formal(),
                    ),
                    ("missing"@, Place::Last.formal()),
                ],
            ),
        ],
    )
}

/// Whether a table keeps one row of each group of another, in the order of `x`, with the
/// columns picked by first.
pub(in crate::kql) open spec fn makes_picked(
    from: Table,
    to: Table,
    per: Seq<Term>,
    x: Term,
    greatest: bool,
    by: Seq<Seq<char>>,
) -> bool {
    &&& to.copies == from.copies
    &&& to.split
        == from.split
    // The order as a value that the reading of the node can be asked of.
    &&& exists|order: Order| #[trigger] order.formal() == order_said(x, greatest)
    &&& is_node(
        to.plan.formal(),
        "keep"@,
        seq![
            ("input"@, from.plan.formal()),
            (
                "n"@,
                opentide_semantics::json::Json::Object(
                    seq![("value"@, 1u32.formal()), ("from"@, From::Engine.formal())],
                ),
            ),
            ("per"@, each(per)),
            ("missing_key"@, MissingKey::Same.formal()),
            ("order"@, order_said(x, greatest)),
        ],
    )
    &&& known(to.columns@) == picked_columns(known(from.columns@), by)
    &&& !to.open
    &&& to.order@.len() == 0
}

/// The names of some columns.
spec fn names_of(of: Seq<String>) -> Seq<Seq<char>> {
    of.map_values(|s: String| s@)
}

} // verus!

/// Whether some name is this one.
#[verus_spec(r =>
    ensures
        r == names_of(names@).contains(name@),
)]
fn has(names: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] names@[j])@ != name@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if names[i].as_str() == name {
            proof! { assert(names_of(names@)[i as int] == name@); }
            return true;
        }
        i += 1;
    }
    proof! {
        assert forall|j: int| 0 <= j < names_of(names@).len() implies #[trigger] names_of(names@)[j]
            != name@ by {
            assert(names@[j]@ != name@);
        }
    }
    false
}

/// Whether no two names are the same.
#[verus_spec(r =>
    ensures
        r == all_differ(names_of(names@)),
)]
fn differ(names: &[String]) -> bool {
    proof_decl! { let ghost all = names_of(names@); }
    let mut seen: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            all == names_of(names@),
            names_of(seen@) == all.take(i as int),
            forall|a: int, b: int| 0 <= a < b < i ==> #[trigger] all[a] != #[trigger] all[b],
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if has(&seen, &names[i]) {
            proof! {
                let j = choose|j: int| 0 <= j < i && #[trigger] all.take(i as int)[j] == all[i as int];
                assert(all[j] == all[i as int]);
            }
            return false;
        }
        proof! {
            assert forall|a: int, b: int| 0 <= a < b < i + 1 implies #[trigger] all[a] != #[trigger] all[b] by {
                if b == i {
                    assert(all.take(i as int)[a] == all[a]);
                }
            }
        }
        seen.push(names[i].clone());
        proof! { assert(names_of(seen@) =~= all.take(i + 1)); }
        i += 1;
    }
    true
}

/// What a `summarize` that picks rows says: whether the greatest is picked, the values that
/// are walked, and the names of their columns.
#[verus_spec(r =>
    ensures
        r is Some == (aggs@.len() == 1 && pick_of(aggs@[0]) is Some && keys@.len() > 0
            && forall|i: int| 0 <= i < keys@.len() ==> key_column(#[trigger] keys@[i]) is Some),
        r matches Some((greatest, values, by)) ==> {
            &&& greatest == greatest_of(aggs@)
            &&& values@.map_values(|e: &Expr| *e) == picked_values(keys@, aggs@)
            &&& names_of(by@) == picked_by(keys@, aggs@)
        },
)]
fn said<'a>(keys: &'a [Item], aggs: &'a [Item]) -> Option<(bool, Vec<&'a Expr>, Vec<String>)> {
    if aggs.len() != 1 || keys.is_empty() {
        return None;
    }
    let Gives::Unnamed(agg) = &aggs[0].gives else {
        return None;
    };
    let Says::Call(call) = &agg.says else {
        return None;
    };
    let greatest = call.name.as_str() == "arg_max";
    if !(greatest || call.name.as_str() == "arg_min") || call.args.len() != 2 {
        return None;
    }
    let star = match &call.args[1] {
        Argument::Star(_) => true,
        Argument::Of(e) => {
            matches!(e.says, Says::Star) && e.at.start == e.outer.start && e.at.end == e.outer.end
        }
        _ => false,
    };
    if !star {
        return None;
    }
    let Argument::Of(x) = &call.args[0] else {
        return None;
    };
    let Says::Name(name) = &x.says else {
        return None;
    };
    proof! {
        assert(pick_of(aggs@[0]) == Some((greatest, name.text@)));
    }
    let mut values: Vec<&Expr> = Vec::new();
    let mut by: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            values@.len() == i,
            by@.len() == i,
            forall|j: int| 0 <= j < i ==> key_column(#[trigger] keys@[j]) is Some,
            forall|j: int| 0 <= j < i ==> *(#[trigger] values@[j]) == values_in(keys@)[j],
            forall|j: int| 0 <= j < i ==> (#[trigger] by@[j])@ == key_column(keys@[j])->0,
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        let Gives::Unnamed(key) = &keys[i].gives else {
            proof! { assert(key_column(keys@[i as int]) is None); }
            return None;
        };
        let Says::Name(column) = &key.says else {
            proof! { assert(key_column(keys@[i as int]) is None); }
            return None;
        };
        proof! {
            assert(column_said(*key) == Some(column.text@));
            assert(values_in(keys@)[i as int] == *key);
        }
        values.push(key);
        by.push(column.text.clone());
        i += 1;
    }
    values.push(x);
    by.push(name.text.clone());
    proof! {
        assert(values@.map_values(|e: &Expr| *e) =~= picked_values(keys@, aggs@));
        assert(names_of(by@) =~= picked_by(keys@, aggs@));
    }
    Some((greatest, values, by))
}

/// Whether the walk here takes a `summarize` of this table: it picks a row of each group by
/// a column, and the keys are columns.
#[verus_spec(r =>
    ensures
        r == (picks_rows(keys@, aggs@)
            && can_pick(table.open, known(table.columns@), picked_by(keys@, aggs@))),
)]
pub(super) fn is_picked(table: &Table, keys: &[Item], aggs: &[Item]) -> bool {
    let Some((_, _, by)) = said(keys, aggs) else {
        return false;
    };
    proof_decl! {
        let ghost all = known(table.columns@).map_values(|c: (Seq<char>, Type)| c.0);
        let ghost wanted = picked_by(keys@, aggs@);
    }
    if !differ(&by) || table.open {
        return false;
    }
    let mut names: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= table.columns@.len(),
            all == known(table.columns@).map_values(|c: (Seq<char>, Type)| c.0),
            names_of(names@) == all.take(i as int),
        decreases table.columns@.len() - i,
    ))]
    while i < table.columns.len() {
        proof_decl! { let ghost so_far = names@; }
        names.push(table.columns[i].0.clone());
        proof! {
            assert(all[i as int] == table.columns@[i as int].0@);
            assert(names_of(names@) =~= names_of(so_far).push(table.columns@[i as int].0@));
            assert(all.take(i + 1) =~= all.take(i as int).push(all[i as int]));
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    if !differ(&names) {
        return false;
    }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= by@.len(),
            wanted == picked_by(keys@, aggs@),
            names_of(by@) == wanted,
            forall|j: int| 0 <= j < n ==> found(known(table.columns@), #[trigger] wanted[j]) is Some,
        decreases by@.len() - n,
    ))]
    while n < by.len() {
        proof! { assert(wanted[n as int] == by@[n as int]@); }
        if type_in(&table.columns, &by[n]).is_none() {
            return false;
        }
        n += 1;
    }
    proof! { assert(wanted.last() == by@[by@.len() - 1]@); }
    !matches!(
        type_in(&table.columns, &by[by.len() - 1]),
        Some(Type::Str | Type::Unknown | Type::Dyn | Type::Guid)
    )
}

/// The columns picked by, then every other one as the table has them.
#[verus_spec(r =>
    ensures
        (forall|i: int|
            0 <= i < by@.len() ==> found(known(columns@), #[trigger] names_of(by@)[i]) is Some)
            ==> known(r@) == picked_columns(known(columns@), names_of(by@)),
)]
fn reordered(columns: &[(String, Type)], by: &[String]) -> Columns {
    proof_decl! {
        let ghost all = known(columns@);
        let ghost names = names_of(by@);
        let ghost there = forall|i: int|
            0 <= i < by@.len() ==> found(all, #[trigger] names[i]) is Some;
        let ghost first = names.map_values(|name: Seq<char>| (name, found(all, name)->0));
        let ghost other = |c: (Seq<char>, Type)| !names.contains(c.0);
    }
    let mut out: Columns = Vec::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= by@.len(),
            all == known(columns@),
            names == names_of(by@),
            there == forall|i: int| 0 <= i < by@.len() ==> found(all, #[trigger] names[i]) is Some,
            first == names.map_values(|name: Seq<char>| (name, found(all, name)->0)),
            there ==> known(out@) == first.take(n as int),
        decreases by@.len() - n,
    ))]
    while n < by.len() {
        proof! { assert(names[n as int] == by@[n as int]@); }
        if let Some(ty) = type_in(columns, &by[n]) {
            out.push((by[n].clone(), ty));
        }
        proof! {
            if there {
                assert(found(all, names[n as int]) is Some);
                assert(known(out@) =~= first.take(n + 1));
            }
        }
        n += 1;
    }
    proof! {
        assert(first.take(n as int) =~= first);
        reveal(Seq::filter);
        assert(all.take(0).filter(other) =~= Seq::empty());
        assert(first + Seq::<(Seq<char>, Type)>::empty() =~= first);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            all == known(columns@),
            names == names_of(by@),
            other == (|c: (Seq<char>, Type)| !names.contains(c.0)),
            there ==> known(out@) == first + all.take(i as int).filter(other),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        let (name, ty) = &columns[i];
        proof_decl! { let ghost so_far = known(out@); }
        proof! {
            assert(all[i as int] == (name@, *ty));
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            reveal(Seq::filter);
        }
        if !has(by, name) {
            out.push((name.clone(), *ty));
            proof! { assert(known(out@) =~= so_far.push((name@, *ty))); }
        }
        proof! {
            if there {
                assert(known(out@) =~= first + all.take(i + 1).filter(other));
            }
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}

#[verus_verify]
impl Kql<'_> {
    /// One row of each group: the first in the order of the value it is picked by, a row
    /// without one last, with the columns of the keys and that one before the others.
    #[verus_spec(r =>
        requires
            picks_rows(keys@, aggs@),
            can_pick(table.open, known(table.columns@), picked_by(keys@, aggs@)),
        ensures
            exists|row0: Row, row1: Row, made: Seq<(Term, Type)>|
                {
                    &&& is_row_of(row0, table)
                    &&& #[trigger] walks_terms(*old(self), row0, *final(self), row1, picked_values(keys@, aggs@), made)
                    &&& table.copies.keeps_none() && table.order@.len() == 0 ==> makes_picked(
                        table,
                        r,
                        made.drop_last().map_values(|m: (Term, Type)| m.0),
                        made.last().0,
                        greatest_of(aggs@),
                        picked_by(keys@, aggs@),
                    )
                },
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the contract reads the stage")
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "one stage: its walk, its columns and its proof"
    )]
    pub(super) fn picked_rows(
        &mut self,
        table: Table,
        keys: &[Item],
        aggs: &[Item],
        of: &Stage,
    ) -> Table {
        let Some((greatest, values, by)) = said(keys, aggs) else {
            proof! { assert(false); }
            return table;
        };
        proof_decl! { let ghost all = picked_values(keys@, aggs@); }
        let mut row = Row::of(&table);
        proof_decl! {
            let ghost row0 = row;
            let ghost mut made: Seq<(Term, Type)> = Seq::empty();
        }
        let mut per: Vec<Term> = Vec::new();
        let mut i = 0;
        proof! {
            assert(walks_terms(*self, row0, *self, row, all.take(0), made));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= values@.len(),
                all == picked_values(keys@, aggs@),
                all == values@.map_values(|e: &Expr| *e),
                per@.len() == i,
                made.len() == i,
                forall|j: int| 0 <= j < i ==> #[trigger] per@[j] == made[j].0,
                walks_terms(*old(self), row0, *self, row, all.take(i as int), made),
            decreases values@.len() - i,
        ))]
        while i < values.len() {
            proof_decl! { let ghost (k1, row1, sofar) = (*self, row, made); }
            let (term, ty) = self.term(values[i], &mut row);
            proof! {
                assert(all[i as int] == *values@[i as int]);
                lemma_one_more_term(*old(self), row0, k1, row1, *self, row, all, i as int, sofar, (term, ty));
                made = sofar.push((term, ty));
            }
            per.push(term);
            i += 1;
        }
        proof! {
            assert(all.take(i as int) =~= all);
            assert(per@.len() == keys@.len() + 1);
        }
        proof_decl! { let ghost row1 = row; }
        let Some(x) = per.pop() else {
            proof! { assert(false); }
            return table;
        };
        proof! { assert(per@ =~= made.drop_last().map_values(|m: (Term, Type)| m.0)); }
        let dir = if greatest { Dir::Desc } else { Dir::Asc };
        proof_decl! { let ghost (was, best, each_key) = (table, x, per@); }
        let table = Self::unordered(table);
        let columns = reordered(&table.columns, &by);
        let order = Order(vec![(x, Choice::of(dir), Choice::of(Place::Last))]);
        proof_decl! { let ghost ordered = order; }
        let limit = Limit::by(From::Engine, 1);
        let keyed = Keys::by(per, MissingKey::Same);
        proof_decl! { let ghost (n_of, by_of) = (limit, keyed); }
        let plan = table.plan.keep(limit, keyed, order);
        let r = Table {
            plan,
            columns,
            ..table
        };
        proof! {
            if was.copies.keeps_none() && was.order@.len() == 0 {
                assert(table == was);
                assert forall|i: int| 0 <= i < by@.len() implies found(known(table.columns@), #[trigger] names_of(by@)[i]) is Some by {
                    assert(names_of(by@)[i] == picked_by(keys@, aggs@)[i]);
                }
            }
            assert(walks_terms(*old(self), row0, *self, row1, picked_values(keys@, aggs@), made));
            assert(is_row_of(row0, was));
            assert(made.drop_last().map_values(|m: (Term, Type)| m.0) =~= each_key);
            assert(made.last().0 == best);
            if was.copies.keeps_none() && was.order@.len() == 0 {
                assert(r.columns == columns);
                assert(known(r.columns@) == picked_columns(known(was.columns@), picked_by(keys@, aggs@)));
                assert(!r.open);
                assert(r.order@.len() == 0);
                let head = seq![
                    ("input"@, was.plan.formal()),
                    ("n"@, n_of.formal()),
                    ("per"@, each(by_of.of())),
                ] + by_of.options() + seq![("order"@, ordered.formal())];
                assert(by_of.of() =~= each_key);
                assert(ordered.formal()->List_0 =~= seq![opentide_semantics::json::Json::Object(seq![
                    ("by"@, best.formal()),
                    ("dir"@, (if greatest { Dir::Desc } else { Dir::Asc }).formal()),
                    ("missing"@, Place::Last.formal()),
                ])]);
                assert(head =~= seq![
                    ("input"@, was.plan.formal()),
                    ("n"@, opentide_semantics::json::Json::Object(seq![("value"@, 1u32.formal()), ("from"@, From::Engine.formal())])),
                    ("per"@, each(each_key)),
                    ("missing_key"@, MissingKey::Same.formal()),
                    ("order"@, ordered.formal()),
                ]);
                assert(ordered.formal() == order_said(best, greatest));
                assert(r.copies == was.copies && r.split == was.split);
                assert(is_node(r.plan.formal(), "keep"@, head));
                assert(makes_picked(was, r, each_key, best, greatest, picked_by(keys@, aggs@)));
            }
        }
        r
    }
}
