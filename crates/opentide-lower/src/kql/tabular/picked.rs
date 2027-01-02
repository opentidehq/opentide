//! `summarize arg_max(x, *) by a, b`, and `arg_min`: one row of each group, as it is (#5243).
//! What the proof is said of is in `kql::picked`.
//!
//! Verus: proved in #6015
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::less;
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
use crate::kql::meaning::tables::grouped::{arg_star, is_internal};
#[cfg(verus_keep_ghost)]
use crate::kql::narrowed::read;
#[cfg(verus_keep_ghost)]
use crate::kql::picked::alone::{is_keep_all, makes_picked_all};
#[cfg(verus_keep_ghost)]
use crate::kql::picked::{
    Shown, argument_column, column_said, greatest_of, key_column, named_in, none_internal, pick_of,
    picked_by, picked_columns, picks_rows, shown_by, shown_of, taken_by,
};
use crate::kql::scalar::Row;
use crate::kql::tree::{Argument, Expr, Gives, Item, Says, Stage};
use crate::kql::types::{Columns, Table, Type, type_in};
#[cfg(verus_keep_ghost)]
use crate::made::each;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{each as each_name, each_pair};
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

/// The values that are walked: each key, then the one a row is picked by, where there is one.
pub(in crate::kql) open spec fn picked_values(keys: Seq<Item>, aggs: Seq<Item>) -> Seq<Expr> {
    if shown_of(aggs).ordered {
        values_in(keys).push(picked_expr(aggs))
    } else {
        values_in(keys)
    }
}

/// The terms of the keys, of those of what is walked.
pub(in crate::kql) open spec fn per_of(made: Seq<(Term, Type)>, shown: Shown) -> Seq<Term> {
    if shown.ordered {
        made.drop_last().map_values(|m: (Term, Type)| m.0)
    } else {
        made.map_values(|m: (Term, Type)| m.0)
    }
}

/// Whether the table is closed, its names all differ, each column picked by is in it, and the
/// one compared has a type that Kusto orders: it refuses a `guid`. With a `*`, whether no column
/// is one that it leaves out.
pub(in crate::kql) open spec fn can_pick(
    open: bool,
    columns: Seq<(Seq<char>, Type)>,
    by: Seq<Seq<char>>,
    shown: Shown,
) -> bool {
    &&& !open
    &&& shown.names is None ==> none_internal(columns)
    &&& forall|i: int|
        0 <= i < named_in(shown).len() ==> found(columns, #[trigger] named_in(shown)[i]) is Some
    &&& all_differ(columns.map_values(|c: (Seq<char>, Type)| c.0))
    &&& forall|i: int| 0 <= i < by.len() ==> found(columns, #[trigger] by[i]) is Some
    &&& shown.ordered ==> {
        &&& found(columns, by.last()) != Some(Type::Str)
        &&& found(columns, by.last()) != Some(Type::Unknown)
        &&& found(columns, by.last()) != Some(Type::Dyn)
        &&& found(columns, by.last()) != Some(Type::Guid)
    }
}

/// Whether a row is the one of a table, with nothing beside its columns.
pub(in crate::kql) open spec fn is_row_of(row: Row, table: Table) -> bool {
    &&& row.columns@ == table.columns@
    &&& row.open == table.open
    &&& row.side is None
    &&& row.windows is None
    &&& row.aggregates is None
    &&& row.search is None
    &&& row.stands is None
}

/// The order by which a row is picked, as the node says it.
pub(in crate::kql) open spec fn order_said(
    x: Term,
    greatest: bool,
    ordered: bool,
) -> opentide_semantics::json::Json {
    opentide_semantics::json::Json::List(
        if !ordered {
            Seq::empty()
        } else {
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
            ]
        },
    )
}

/// Whether a node is a `keep` of one row of each group, in the order of `x`, or in none.
pub(in crate::kql) open spec fn is_keep_of(
    node: opentide_semantics::json::Json,
    from: opentide_semantics::json::Json,
    per: Seq<Term>,
    x: Term,
    greatest: bool,
    ordered: bool,
) -> bool {
    is_node(
        node,
        "keep"@,
        seq![
            ("input"@, from),
            (
                "n"@,
                opentide_semantics::json::Json::Object(
                    seq![("value"@, 1u32.formal()), ("from"@, From::Engine.formal())],
                ),
            ),
            ("per"@, each(per)),
            ("missing_key"@, MissingKey::Same.formal()),
            ("order"@, order_said(x, greatest, ordered)),
        ],
    )
}

/// Whether a node is another with these columns alone.
pub(in crate::kql) open spec fn is_only(
    node: opentide_semantics::json::Json,
    kept: opentide_semantics::json::Json,
    names: Seq<String>,
) -> bool {
    is_node(
        node,
        "map"@,
        seq![("input"@, kept), ("set"@, each_pair(Seq::empty())), ("keep"@, each_name(names))],
    )
}

/// Whether a table keeps one row of each group of another, in the order of `x`, with the
/// columns picked by first, and with those that are named alone where some are.
pub(in crate::kql) open spec fn makes_picked(
    from: Table,
    to: Table,
    per: Seq<Term>,
    x: Term,
    greatest: bool,
    by: Seq<Seq<char>>,
    shown: Shown,
) -> bool {
    &&& to.copies == from.copies
    &&& to.split
        == from.split
    // The order as a value that the reading of the node can be asked of.
    &&& exists|order: Order| #[trigger] order.formal() == order_said(x, greatest, shown.ordered)
    &&& match shown.names {
        None => is_keep_of(to.plan.formal(), from.plan.formal(), per, x, greatest, shown.ordered),
        Some(names) => exists|kept: opentide_semantics::json::Json, list: Seq<String>|
            {
                &&& #[trigger] is_only(to.plan.formal(), kept, list)
                &&& is_keep_of(kept, from.plan.formal(), per, x, greatest, shown.ordered)
                &&& read(list) == by + names
            },
    }
    &&& known(to.columns@) == picked_columns(known(from.columns@), by, shown)
    &&& !to.open
    &&& to.order@.len() == 0
}

/// The names of some columns.
pub(in crate::kql) open spec fn names_of(of: Seq<String>) -> Seq<Seq<char>> {
    of.map_values(|s: String| s@)
}

} // verus!
/// Whether some name is this one.
#[verus_spec(r =>
    ensures
        r == names_of(names@).contains(name@),
)]
pub(super) fn has(names: &[String], name: &str) -> bool {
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
pub(super) fn differ(names: &[String]) -> bool {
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
        r is Some == (aggs@.len() == 1 && pick_of(aggs@[0]) is Some
            && forall|i: int| 0 <= i < keys@.len() ==> key_column(#[trigger] keys@[i]) is Some),
        r matches Some((greatest, values, by, star, ordered)) ==> {
            &&& greatest == greatest_of(aggs@)
            &&& values@.map_values(|e: &Expr| *e) == picked_values(keys@, aggs@)
            &&& names_of(by@) == picked_by(keys@, aggs@) + named_in(shown_of(aggs@))
            &&& star == (shown_of(aggs@).names is None)
            &&& ordered == shown_of(aggs@).ordered
        },
)]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[expect(
    clippy::type_complexity,
    clippy::too_many_lines,
    clippy::bool_to_int_with_if,
    reason = "one reading of the call with its proof; the verifier has no `From<bool>`"
)]
pub(super) fn said<'a>(
    keys: &'a [Item],
    aggs: &'a [Item],
) -> Option<(bool, Vec<&'a Expr>, Vec<String>, bool, bool)> {
    if aggs.len() != 1 {
        return None;
    }
    let Gives::Unnamed(agg) = &aggs[0].gives else {
        return None;
    };
    let Says::Call(call) = &agg.says else {
        return None;
    };
    let greatest = call.name.as_str() == "arg_max";
    let ordered = call.name.as_str() != "take_any";
    proof! {
        reveal_strlit("take_any");
        reveal_strlit("arg_max");
        reveal_strlit("arg_min");
    }
    if ordered && (!(greatest || call.name.as_str() == "arg_min") || call.args.len() < 2) {
        return None;
    }
    if call.args.is_empty() {
        return None;
    }
    // Where what follows what is picked by begins.
    let first = if ordered { 1 } else { 0 };
    let star = call.args.len() == first + 1
        && match &call.args[first] {
            Argument::Star(_) => true,
            Argument::Of(e) => {
                matches!(e.says, Says::Star)
                    && e.at.start == e.outer.start
                    && e.at.end == e.outer.end
            }
            _ => false,
        };
    let mut named: Vec<String> = Vec::new();
    if !star {
        if !ordered && call.args.len() < 2 {
            return None;
        }
        let mut k = first;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                first <= k <= call.args@.len(),
                named@.len() == k - first,
                forall|j: int| first <= j < k ==> argument_column(#[trigger] call.args@[j])
                    == Some(named@[j - first]@),
            decreases call.args@.len() - k,
        ))]
        while k < call.args.len() {
            let Argument::Of(a) = &call.args[k] else {
                proof! { assert(argument_column(call.args@[k as int]) is None); }
                return None;
            };
            let Says::Name(column) = &a.says else {
                proof! { assert(argument_column(call.args@[k as int]) is None); }
                return None;
            };
            proof! { assert(argument_column(call.args@[k as int]) == Some(column.text@)); }
            named.push(column.text.clone());
            k += 1;
        }
    }
    let picked = if ordered {
        let Argument::Of(x) = &call.args[0] else {
            return None;
        };
        let Says::Name(name) = &x.says else {
            return None;
        };
        proof! { assert(argument_column(call.args@[0]) == Some(name.text@)); }
        Some((x, name))
    } else {
        None
    };
    proof_decl! {
        let ghost names = if star { None } else { Some(names_of(named@)) };
        let ghost shown = Shown { ordered, names };
        let ghost x = match picked { Some((_, name)) => name.text@, None => Seq::empty() };
    }
    proof! {
        if !star {
            let list = Seq::new((call.args@.len() - first) as nat, |i: int| argument_column(call.args@[i + first])->0);
            assert(list =~= names_of(named@));
        }
        if ordered {
            assert(shown_by(call.args@) == Some(shown));
        } else {
            if !star {
                assert(Seq::new(call.args@.len(), |i: int| argument_column(call.args@[i])->0) =~= names_of(named@));
                assert forall|i: int| 0 <= i < call.args@.len() implies argument_column(#[trigger] call.args@[i]) is Some by {}
            }
            assert(taken_by(call.args@) == Some(shown));
        }
        assert(pick_of(aggs@[0]) == Some((greatest, x, shown)));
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
    if let Some((x, name)) = picked {
        values.push(x);
        by.push(name.text.clone());
    }
    proof! {
        assert(values@.map_values(|e: &Expr| *e) =~= picked_values(keys@, aggs@));
        assert(names_of(by@) =~= picked_by(keys@, aggs@));
    }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= named@.len(),
            names_of(by@) == picked_by(keys@, aggs@) + names_of(named@).take(n as int),
        decreases named@.len() - n,
    ))]
    while n < named.len() {
        proof_decl! { let ghost before = by@; }
        by.push(named[n].clone());
        proof! {
            assert(names_of(by@) =~= names_of(before).push(named@[n as int]@));
            assert(names_of(named@).take(n + 1) =~= names_of(named@).take(n as int).push(named@[n as int]@));
        }
        n += 1;
    }
    proof! {
        assert(names_of(named@).take(n as int) =~= names_of(named@));
        assert(names_of(named@) =~= named_in(shown));
    }
    Some((greatest, values, by, star, ordered))
}

/// Whether some column is one of the engine's own, which `*` leaves out.
#[verus_spec(r =>
    ensures
        r == !none_internal(known(columns@)),
)]
fn any_internal(columns: &[(String, Type)]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            forall|j: int| 0 <= j < i ==> !is_internal((#[trigger] known(columns@)[j]).0),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        let name = columns[i].0.as_str();
        proof! { assert(known(columns@)[i as int].0 == name@); }
        if name.unicode_len() > 0 && name.get_char(0) == '$' {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether the walk here takes a `summarize` of this table: it picks a row of each group by
/// a column, and the keys are columns.
#[verus_spec(r =>
    ensures
        r == (picks_rows(keys@, aggs@)
            && can_pick(table.open, known(table.columns@), picked_by(keys@, aggs@), shown_of(aggs@))),
)]
pub(super) fn is_picked(table: &Table, keys: &[Item], aggs: &[Item]) -> bool {
    !keys.is_empty() && can_take(table, keys, aggs)
}

/// The same of a `summarize` with keys or without: one aggregate that picks a row, keys that
/// are columns, and a table to pick from.
#[verus_spec(r =>
    ensures
        r == (aggs@.len() == 1 && pick_of(aggs@[0]) is Some
            && (forall|i: int| 0 <= i < keys@.len() ==> key_column(#[trigger] keys@[i]) is Some)
            && all_differ(picked_by(keys@, aggs@) + named_in(shown_of(aggs@)))
            && can_pick(table.open, known(table.columns@), picked_by(keys@, aggs@), shown_of(aggs@))),
)]
pub(super) fn can_take(table: &Table, keys: &[Item], aggs: &[Item]) -> bool {
    let Some((_, values, by, star, ordered)) = said(keys, aggs) else {
        return false;
    };
    proof_decl! {
        let ghost all = known(table.columns@).map_values(|c: (Seq<char>, Type)| c.0);
        let ghost wanted = picked_by(keys@, aggs@) + named_in(shown_of(aggs@));
        let ghost few = picked_by(keys@, aggs@);
        let ghost more = named_in(shown_of(aggs@));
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
    if !differ(&names) || (star && any_internal(&table.columns)) {
        return false;
    }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            few == picked_by(keys@, aggs@),
            more == named_in(shown_of(aggs@)),
            n <= by@.len(),
            wanted == picked_by(keys@, aggs@) + named_in(shown_of(aggs@)),
            names_of(by@) == wanted,
            forall|j: int| 0 <= j < n ==> found(known(table.columns@), #[trigger] wanted[j]) is Some,
        decreases by@.len() - n,
    ))]
    while n < by.len() {
        proof! { assert(wanted[n as int] == by@[n as int]@); }
        if type_in(&table.columns, &by[n]).is_none() {
            proof! {
                assert(names_of(by@).len() == by@.len());
                assert(wanted.len() == few.len() + more.len());
                assert(wanted[n as int] == by@[n as int]@);
                if n < few.len() {
                    assert(wanted[n as int] == few[n as int]);
                } else {
                    assert(wanted[n as int] == more[n - few.len()]);
                }
            }
            return false;
        }
        n += 1;
    }
    proof! {
        assert(values@.map_values(|e: &Expr| *e).len() == values@.len());
        assert(values@.len() == keys@.len() + (if ordered { 1int } else { 0 }));
        assert(few.len() == values@.len());
        assert(wanted.len() == names_of(by@).len());
        assert forall|j: int| 0 <= j < few.len() implies found(known(table.columns@), #[trigger] few[j]) is Some by {
            assert(wanted[j] == few[j]);
        }
        assert forall|j: int| 0 <= j < more.len() implies found(known(table.columns@), #[trigger] more[j]) is Some by {
            assert(wanted[few.len() + j] == more[j]);
        }
        if ordered {
            assert(few.last() == by@[values@.len() - 1]@) by {
                assert(wanted[values@.len() - 1] == few.last());
            }
        }
    }
    !ordered
        || !matches!(
            type_in(&table.columns, &by[values.len() - 1]),
            Some(Type::Str | Type::Unknown | Type::Dyn | Type::Guid)
        )
}

/// The columns named, then, where asked for, every other one as the table has them.
#[verus_spec(r =>
    ensures
        (forall|i: int|
            0 <= i < by@.len() ==> found(known(columns@), #[trigger] names_of(by@)[i]) is Some)
            ==> known(r@) == picked_columns(
            known(columns@),
            names_of(by@),
            Shown { ordered: false, names: if rest { None } else { Some(Seq::empty()) } },
        ),
)]
pub(super) fn reordered(columns: &[(String, Type)], by: &[String], rest: bool) -> Columns {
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
        assert(names + Seq::<Seq<char>>::empty() =~= names);
    }
    if !rest {
        return out;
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
            of.is matches crate::kql::tree::Does::Summarize(some, by) && some@ == aggs@ && by@ == keys@,
            aggs@.len() == 1,
            pick_of(aggs@[0]) is Some,
            forall|i: int| 0 <= i < keys@.len() ==> key_column(#[trigger] keys@[i]) is Some,
            can_pick(table.open, known(table.columns@), picked_by(keys@, aggs@), shown_of(aggs@)),
        ensures
            exists|row0: Row, row1: Row, made: Seq<(Term, Type)>|
                {
                    &&& is_row_of(row0, table)
                    &&& #[trigger] walks_terms(*old(self), row0, *final(self), row1, picked_values(keys@, aggs@), made)
                    &&& keys@.len() == 0 && table.copies.keeps_none() && table.order@.len() == 0
                        ==> makes_picked_all(
                        table,
                        r,
                        made.last().0,
                        greatest_of(aggs@),
                        picked_by(keys@, aggs@),
                        shown_of(aggs@),
                    )
                    &&& keys@.len() > 0 && table.copies.keeps_none() && table.order@.len() == 0 ==> makes_picked(
                        table,
                        r,
                        per_of(made, shown_of(aggs@)),
                        made.last().0,
                        greatest_of(aggs@),
                        picked_by(keys@, aggs@),
                        shown_of(aggs@),
                    )
                },
        decreases *of, 4nat,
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
        let Some((greatest, values, by, star, ordered)) = said(keys, aggs) else {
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
                less::are_items_of(keys@, *of),
                less::are_items_of(aggs@, *of),
                aggs@.len() == 1,
                pick_of(aggs@[0]) is Some,
                forall|k: int| 0 <= k < keys@.len() ==> key_column(#[trigger] keys@[k]) is Some,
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
            proof! {
                assert(all[i as int] == *values@[i as int]);
                assert(aggs@ =~= seq![aggs@[0]]);
                less::lemma_picked_less(*of, keys@, aggs@, 0, i as int);
            }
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
            assert(per@.len() == keys@.len() + (if ordered { 1int } else { 0 }));
        }
        proof_decl! { let ghost row1 = row; }
        proof_decl! { let ghost walked = per@; }
        let x = if ordered { per.pop() } else { None };
        proof! {
            assert(ordered ==> x is Some);
            assert(per@ =~= per_of(made, shown_of(aggs@)));
        }
        let dir = if greatest { Dir::Desc } else { Dir::Asc };
        proof_decl! {
            let ghost (was, each_key) = (table, per@);
            let ghost best = made.last().0;
            assert(ordered ==> x == Some(best));
        }
        let table = Self::unordered(table);
        let columns = reordered(&table.columns, &by, star);
        proof_decl! { let ghost listed = by@; }
        let order = Order(match x {
            Some(x) => vec![(x, Choice::of(dir), Choice::of(Place::Last))],
            None => Vec::new(),
        });
        proof_decl! { let ghost ordered_by = order; }
        let limit = Limit::by(From::Engine, 1);
        let keyed = Keys::by(per, MissingKey::Same);
        proof_decl! { let ghost (n_of, by_of) = (limit, keyed); }
        let kept = table.plan.keep(limit, keyed, order);
        proof_decl! { let ghost keep_of = kept.formal(); }
        let plan = if star {
            kept
        } else {
            kept.project(Vec::new(), by)
        };
        let r = Table {
            plan,
            columns,
            ..table
        };
        proof! {
            if was.copies.keeps_none() && was.order@.len() == 0 {
                assert(table == was);
                let (few, more) = (picked_by(keys@, aggs@), named_in(shown_of(aggs@)));
                assert(names_of(listed) == few + more);
                assert(names_of(listed).len() == listed.len());
                assert forall|i: int| 0 <= i < listed.len() implies found(known(table.columns@), #[trigger] names_of(listed)[i]) is Some by {
                    assert(names_of(listed)[i] == (few + more)[i]);
                    if i >= few.len() {
                        assert((few + more)[i] == more[i - few.len()]);
                    }
                }
                if star {
                    assert(few + more =~= few);
                }
            }
            assert(walks_terms(*old(self), row0, *self, row1, picked_values(keys@, aggs@), made));
            assert(is_row_of(row0, was));
            assert(per_of(made, shown_of(aggs@)) =~= each_key);
            if was.copies.keeps_none() && was.order@.len() == 0 {
                assert(r.columns == columns);
                assert(known(r.columns@) == picked_columns(known(was.columns@), picked_by(keys@, aggs@), shown_of(aggs@))) by {
                    if !star {
                        assert(names_of(listed) + Seq::<Seq<char>>::empty() =~= names_of(listed));
                    }
                }
                assert(!r.open);
                assert(r.order@.len() == 0);
                assert(each_key.len() == keys@.len());
                let head = seq![
                    ("input"@, was.plan.formal()),
                    ("n"@, n_of.formal()),
                    ("per"@, each(by_of.of())),
                ] + by_of.options() + seq![("order"@, ordered_by.formal())];
                assert(by_of.of() =~= each_key);
                assert(ordered_by.formal() == order_said(best, greatest, shown_of(aggs@).ordered)) by {
                    assert(ordered_by.formal()->List_0 =~= order_said(best, greatest, shown_of(aggs@).ordered)->List_0);
                }
                assert(r.copies == was.copies && r.split == was.split);
                let n_said = opentide_semantics::json::Json::Object(seq![("value"@, 1u32.formal()), ("from"@, From::Engine.formal())]);
                if keys@.len() > 0 {
                    assert(head =~= seq![
                        ("input"@, was.plan.formal()),
                        ("n"@, n_said),
                        ("per"@, each(each_key)),
                        ("missing_key"@, MissingKey::Same.formal()),
                        ("order"@, ordered_by.formal()),
                    ]);
                    assert(is_keep_of(keep_of, was.plan.formal(), each_key, best, greatest, shown_of(aggs@).ordered));
                } else {
                    assert(each_key =~= Seq::<Term>::empty());
                    assert(head =~= seq![
                        ("input"@, was.plan.formal()),
                        ("n"@, n_said),
                        ("per"@, each(Seq::<Term>::empty())),
                        ("order"@, ordered_by.formal()),
                    ]);
                    assert(is_keep_all(keep_of, was.plan.formal(), best, greatest, shown_of(aggs@).ordered));
                }
                if !star {
                    assert(is_only(r.plan.formal(), keep_of, listed));
                    assert(read(listed) =~= picked_by(keys@, aggs@) + named_in(shown_of(aggs@)));
                }
                if keys@.len() > 0 {
                    assert(makes_picked(was, r, each_key, best, greatest, picked_by(keys@, aggs@), shown_of(aggs@)));
                } else {
                    assert(makes_picked_all(was, r, best, greatest, picked_by(keys@, aggs@), shown_of(aggs@)));
                }
            }
        }
        r
    }
}
