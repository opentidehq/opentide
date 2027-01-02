//! `mv-expand … to typeof(T)` of columns by their names: the walk that is proved (#5243). The
//! lists of the elements that are asked as a type are kept in hidden columns, and each element
//! is taken out of its list. What the proof is said of is in `kql::kept`.
//!
//! Verus: pending #5243

use vstd::prelude::*;

use super::computed::as_hidden;
use super::cut::count_written;
use super::expand::is_asked;
use super::held;
use super::lists::{columns_by_name, is_a_list};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Op, Plan, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::kql::beside::lemma_found_has;
#[cfg(verus_keep_ghost)]
use crate::kql::cast::{are_casts, casts_in, is_cast};
#[cfg(verus_keep_ghost)]
use crate::kql::computed::{as_list, hides_as};
#[cfg(verus_keep_ghost)]
use crate::kql::cut::keeps_so_many;
#[cfg(verus_keep_ghost)]
use crate::kql::frame::known;
#[cfg(verus_keep_ghost)]
use crate::kql::hidden::hidden;
#[cfg(verus_keep_ghost)]
use crate::kql::kept::{
    are_elements, are_held, are_kept, gone_of, is_element_term, is_kept, kept_by,
    lemma_index_member, lemma_kept_alone, lemma_of_casts, lemma_same_hidden, numbered_as, of_casts,
    source_of,
};
#[cfg(verus_keep_ghost)]
use crate::kql::limited::asks_before;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::rows::has_column;
#[cfg(verus_keep_ghost)]
use crate::kql::spread::{
    are_pairs, index_of, is_filter, lemma_spread_columns_alone, list_of as meant_list, makes,
    members, name_of, spread_columns, text_of,
};
use crate::kql::tree::Expand;
use crate::kql::types::{Table, Type};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{each_two, is_node};
#[cfg(verus_keep_ghost)]
use crate::made::{compares, each, each_pair, says_term};
#[cfg(verus_keep_ghost)]
use crate::profile::RowsSay;
use crate::words::{DropKeep, Maps, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

verus! {

/// One list more: what is set in its hidden column, if its elements are asked as a type.
proof fn lemma_one_more_held(x: Expand, i: int, set: Seq<(String, Term)>, one: (String, Term))
    requires
        0 <= i < x.lists@.len(),
        is_cast(x.lists@[i]),
        are_held(set, x, i as nat),
        one.0@ == hides_as(x, i),
        forall|z: means::Term| #[trigger]
            says_term(one.1.formal(), z) ==> z == means::Term::Held(
                meant_list(x.lists@[i].0)->0,
                None,
            ),
    ensures
        are_held(set.push(one), x, (i + 1) as nat),
{
    lemma_of_casts(x, i as nat, |k: int| hides_as(x, k));
    let all = set.push(one);
    assert forall|k: int| 0 <= k < i + 1 && is_cast(#[trigger] x.lists@[k]) implies ({
        let of = all[casts_in(x, k as nat) as int];
        &&& of.0@ == hides_as(x, k)
        &&& forall|y: means::Term| #[trigger]
            says_term(of.1.formal(), y) ==> y == means::Term::Held(
                meant_list(x.lists@[k].0)->0,
                None,
            )
    }) by {
        let m = casts_in(x, k as nat) as int;
        if k < i {
            assert(all[m] == set[m]);
        } else {
            assert(all[m] == one);
        }
    }
}

/// Whether these are the hidden columns, each with the name of its elements.
spec fn are_kept_names(kept: Seq<(String, String)>, x: Expand, n: nat) -> bool {
    &&& kept.len() == casts_in(x, n)
    &&& forall|k: int|
        0 <= k < n && is_cast(#[trigger] x.lists@[k]) ==> {
            &&& kept[casts_in(x, k as nat) as int].0@ == hides_as(x, k)
            &&& kept[casts_in(x, k as nat) as int].1@ == name_of(x.lists@[k].0)
        }
}

/// The same of its name.
proof fn lemma_one_more_name(x: Expand, i: int, kept: Seq<(String, String)>, one: (String, String))
    requires
        0 <= i < x.lists@.len(),
        is_cast(x.lists@[i]),
        are_kept_names(kept, x, i as nat),
        one.0@ == hides_as(x, i),
        one.1@ == name_of(x.lists@[i].0),
    ensures
        are_kept_names(kept.push(one), x, (i + 1) as nat),
{
    lemma_of_casts(x, i as nat, |k: int| hides_as(x, k));
    let all = kept.push(one);
    assert forall|k: int| 0 <= k < i + 1 && is_cast(#[trigger] x.lists@[k]) implies ({
        &&& all[casts_in(x, k as nat) as int].0@ == hides_as(x, k)
        &&& all[casts_in(x, k as nat) as int].1@ == name_of(x.lists@[k].0)
    }) by {
        let m = casts_in(x, k as nat) as int;
        if k < i {
            assert(all[m] == kept[m]);
        } else {
            assert(all[m] == one);
        }
    }
}

/// Whether these are the columns that the elements come out of, each with its own name.
spec fn are_sources(from: Seq<(String, String)>, x: Expand, n: nat) -> bool {
    &&& from.len() == n
    &&& forall|k: int|
        0 <= k < n ==> (#[trigger] from[k]).0@ == source_of(x, k) && from[k].1@ == name_of(
            x.lists@[k].0,
        )
}

/// Whether the rows of an expansion are those of another plan with the number of each element,
/// no more of them than `most`, and each element whose list is kept as it stands in it.
pub(super) open spec fn numbered_by(
    from: formal::Json,
    to: formal::Json,
    pairs: Seq<(String, String)>,
    place: Seq<char>,
    most: Option<i64>,
    kept: Seq<(String, String)>,
    counted: formal::Json,
    cut: formal::Json,
    made: Seq<(String, Term)>,
) -> bool {
    &&& is_node(counted, "expand"@, members(from, pairs, Some(place)))
    &&& match most {
        None => cut == counted,
        Some(m) => exists|of: Predicate| #[trigger]
            is_filter(cut, counted, of) && asks_before(of, place, m),
    }
    &&& is_node(to, "map"@, seq![("input"@, cut), ("set"@, each_pair(made))])
    &&& made.len() == kept.len()
    &&& forall|i: int|
        0 <= i < kept.len() ==> {
            &&& (#[trigger] made[i]).0@ == kept[i].1@
            &&& forall|y: means::Term| #[trigger]
                says_term(made[i].1.formal(), y) ==> is_element_term(
                    y,
                    kept[i].0@,
                    place,
                    kept[i].1@,
                )
        }
}

} // verus!

/// The rows of an expansion with the number of each element in `place`: with no
/// more of them than `most`, and each element whose own list is `kept` as it
/// stands in that list.
#[verus_verify]
#[verus_spec(r =>
    ensures
        kept@.len() > 0 ==> forall|from: formal::Json, pairs: Seq<(String, String)>| #[trigger]
            is_node(plan.formal(), "expand"@, members(from, pairs, None)) ==> exists|
                counted: formal::Json,
                cut: formal::Json,
                made: Seq<(String, Term)>,
            |
                #[trigger] numbered_by(
                    from,
                    r.formal(),
                    pairs,
                    place@,
                    most,
                    kept@,
                    counted,
                    cut,
                    made,
                ),
)]
pub(super) fn numbered(
    plan: Plan,
    place: &str,
    most: Option<i64>,
    kept: &[(String, String)],
) -> Plan {
    proof_decl! { let ghost spread = plan.formal(); }
    let plan = plan.with("index", place);
    proof_decl! { let ghost counted = plan.formal(); }
    let plan = match most {
        Some(most) => {
            // What no list gave an element is one row, with the number 0.
            let (number, limit) = (
                Term::field(place, None),
                Term::constant(Constant::Int(most)),
            );
            proof_decl! { let ghost (x, c) = (number, limit); }
            let all = vec![limit];
            proof! { assert(all@ =~= seq![c]); }
            let under = Predicate::test(number, Op::Lt, all, Truth::True);
            proof_decl! { let ghost test = under; }
            proof! {
                assert(compares(under.formal(), x.formal(), Op::Lt, each(seq![c]), Truth::True.formal()));
                assert(asks_before(test, place@, most));
            }
            let plan = plan.filter(under);
            proof! { assert(is_filter(plan.formal(), counted, test)); }
            plan
        }
        None => plan,
    };
    proof_decl! { let ghost cut = plan.formal(); }
    if kept.is_empty() {
        return plan;
    }
    let mut made: Vec<(String, Term)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= kept@.len(),
            made@.len() == i,
            forall|k: int| 0 <= k < i ==> {
                &&& (#[trigger] made@[k]).0@ == kept@[k].1@
                &&& forall|y: means::Term| #[trigger] says_term(made@[k].1.formal(), y)
                    ==> is_element_term(y, kept@[k].0@, place@, kept@[k].1@)
            },
        decreases kept@.len() - i,
    ))]
    while i < kept.len() {
        let (list, name) = &kept[i];
        made.push(held::element(name, list, place));
        i += 1;
    }
    proof_decl! { let ghost all = made@; }
    let r = plan.map(made);
    proof! {
        assert forall|from: formal::Json, pairs: Seq<(String, String)>| #[trigger]
            is_node(spread, "expand"@, members(from, pairs, None)) implies exists|
            counted: formal::Json,
            cut: formal::Json,
            made: Seq<(String, Term)>,
        |
            #[trigger] numbered_by(
                from,
                r.formal(),
                pairs,
                place@,
                most,
                kept@,
                counted,
                cut,
                made,
            ) by {
            lemma_index_member(spread, counted, from, pairs, place@);
            assert(numbered_by(
                from,
                r.formal(),
                pairs,
                place@,
                most,
                kept@,
                counted,
                cut,
                all,
            ));
        }
    }
    r
}

/// Whether a name is one of those that later stages make rows of.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == later@.map_values(|n: String| n@).contains(name@),
)]
fn is_later(later: &[String], name: &str) -> bool {
    let mut i = 0;
    proof_decl! { let ghost texts = later@.map_values(|n: String| n@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= later@.len(),
            texts == later@.map_values(|n: String| n@),
            forall|k: int| 0 <= k < i ==> (#[trigger] texts[k]) != name@,
        decreases later@.len() - i,
    ))]
    while i < later.len() {
        if later[i].as_str() == name {
            proof! { assert(texts[i as int] == name@); }
            return true;
        }
        i += 1;
    }
    false
}

/// Each list with the column that it is, where some are asked as a type and each of those can
/// be kept in a column of its own.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r is Some == are_kept(known(table.columns@), *of),
        r matches Some(pairs) ==> are_pairs(pairs@, *of),
)]
pub(super) fn lists_to_keep(table: &Table, of: &Expand) -> Option<Vec<(String, String)>> {
    let pairs = columns_by_name(table, of)?;
    let mut asked = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.lists@.len() == pairs@.len(),
            are_pairs(pairs@, *of),
            asked == exists|k: int| 0 <= k < i && is_cast(#[trigger] of.lists@[k]),
            forall|k: int|
                0 <= k < i ==> !has_column(known(table.columns@), #[trigger] hides_as(*of, k)),
            forall|j: int, k: int|
                0 <= j < of.lists@.len() && 0 <= k < i ==> name_of((#[trigger] of.lists@[j]).0)
                    != #[trigger] hides_as(*of, k),
            forall|k: int|
                0 <= k < i && !is_cast(#[trigger] of.lists@[k]) ==> !of.later@.map_values(
                    |n: String| n@,
                ).contains(name_of(of.lists@[k].0)),
        decreases of.lists@.len() - i,
    ))]
    while i < of.lists.len() {
        proof! { assert(makes(pairs@[i as int], of.lists@[i as int].0)); }
        let name = &pairs[i].1;
        let is_one = is_asked(of.lists[i].1);
        // An element that a later stage makes rows of has its list kept too.
        if !is_one && is_later(&of.later, name) {
            return None;
        }
        let hidden = as_hidden(name);
        proof! {
            lemma_found_has(known(table.columns@), hidden@);
            assert(hides_as(*of, i as int) == as_list(name@));
        }
        if table.find(&hidden).is_some() {
            return None;
        }
        if is_a_list(&pairs, &hidden) {
            proof! {
                let j = choose|j: int|
                    0 <= j < pairs@.len() && (#[trigger] pairs@[j]).1@ == hidden@;
                assert(makes(pairs@[j], of.lists@[j].0));
                assert(name_of(of.lists@[j].0) == hides_as(*of, i as int));
            }
            return None;
        }
        proof! {
            assert forall|j: int| 0 <= j < of.lists@.len() implies name_of(
                (#[trigger] of.lists@[j]).0,
            ) != hides_as(*of, i as int) by {
                assert(makes(pairs@[j], of.lists@[j].0));
                assert(pairs@[j].1@ != hidden@);
            }
        }
        asked = asked || is_one;
        i += 1;
    }
    if !asked {
        return None;
    }
    Some(pairs)
}

/// A row for each element of these columns, with the elements that are asked as a type taken out
/// of their lists, which are kept beside them, and then made that; and the number of each element
/// where the stage has a column for it, under `place`.
#[verus_verify]
#[verus_spec(r =>
    requires
        are_pairs(pairs@, *of),
        are_kept(known(table.columns@), *of),
        of.limit is Some ==> keeps_so_many(of.limit),
        place is Some == of.index is Some,
    ensures
        forall|x: Expand, rows: RowsSay| x == (Expand { index: x.index, ..*of }) && index_of(x)
            == text_of(place) && table.copies.keeps_none() && table.order@.len() == 0
            && are_casts(then@, *of, rows, of.lists@.len()) ==> #[trigger] is_kept(
            table,
            r,
            x,
            rows,
        ),
)]
#[expect(clippy::too_many_lines, reason = "most of the lines are its proof")]
#[expect(clippy::manual_map, reason = "Verus takes no closure here")]
pub(super) fn spread_kept(
    mut table: Table,
    of: &Expand,
    pairs: Vec<(String, String)>,
    then: Vec<(String, Term)>,
    place: Option<&String>,
) -> Table {
    proof_decl! { let ghost (was, casts) = (table, then@); }
    // The hidden columns, each set to its list; what the node expands; and each hidden column
    // with the name of its elements.
    let mut set: Vec<(String, Term)> = Vec::new();
    let mut from: Vec<(String, String)> = Vec::new();
    let mut gone: Vec<String> = Vec::new();
    let mut kept: Vec<(String, String)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pairs@.len() == of.lists@.len(),
            are_pairs(pairs@, *of),
            table == (Table { columns: table.columns, copies: table.copies, ..was }),
            was.copies.keeps_none() ==> table.copies.keeps_none(),
            known(table.columns@) == spread_columns(known(was.columns@), *of, i as nat),
            are_held(set@, *of, i as nat),
            are_sources(from@, *of, i as nat),
            are_kept_names(kept@, *of, i as nat),
            gone@.map_values(|n: String| n@) == of_casts(*of, i as nat, |k: int| hides_as(*of, k)),
        decreases pairs@.len() - i,
    ))]
    while i < pairs.len() {
        proof! {
            assert(makes(pairs@[i as int], of.lists@[i as int].0));
            lemma_of_casts(*of, i as nat, |k: int| hides_as(*of, k));
        }
        proof_decl! { let ghost (sets, froms, gones, keeps) = (set@, from@, gone@, kept@); }
        let (column, name) = (&pairs[i].0, &pairs[i].1);
        let to = of.lists[i].1;
        if is_asked(to) {
            let hidden = as_hidden(name);
            let list = Term::held(column, None);
            set.push((hidden.clone(), list));
            gone.push(hidden.clone());
            kept.push((hidden.clone(), name.clone()));
            from.push((hidden, name.clone()));
        } else {
            from.push((column.clone(), name.clone()));
        }
        let ty = match to {
            Some(to) => to,
            None => Type::Dyn,
        };
        table.set(name, ty);
        proof! {
            let (x, n) = (*of, i as int);
            if is_cast(x.lists@[n]) {
                lemma_one_more_held(x, n, sets, set@.last());
                lemma_one_more_name(x, n, keeps, kept@.last());
                assert(set@ =~= sets.push(set@.last()));
                assert(kept@ =~= keeps.push(kept@.last()));
            }
            assert(from@ =~= froms.push(from@.last()));
            assert(are_sources(from@, x, (n + 1) as nat));
            assert(gone@.map_values(|s: String| s@) =~= of_casts(
                x,
                (n + 1) as nat,
                |k: int| hides_as(x, k),
            ));
        }
        i += 1;
    }
    proof_decl! { let ghost (sets, froms, keeps) = (set@, from@, kept@); }
    // Each element whose list is kept has that list.
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= kept@.len(),
            table == (Table { columns: table.columns, copies: table.copies, ..was }),
            was.copies.keeps_none() ==> table.copies.keeps_none(),
            known(table.columns@) == spread_columns(known(was.columns@), *of, of.lists@.len()),
        decreases kept@.len() - i,
    ))]
    while i < kept.len() {
        table.copies.says(&kept[i].1, true);
        i += 1;
    }
    let most = match &of.limit {
        Some(n) => match count_written(n) {
            Some(n) => Some(i64::from(n)),
            None => None,
        },
        None => None,
    };
    let number = match place {
        Some(index) => {
            table.set(index, Type::Long);
            index.clone()
        }
        None => {
            let hidden = "index::1".to_owned();
            gone.push(hidden.clone());
            hidden
        }
    };
    proof_decl! { let ghost (input, gones) = (table.plan.formal(), gone@); }
    let plan = table.plan.map(set);
    proof_decl! { let ghost a = plan.formal(); }
    let plan = plan.expand(from, DropKeep::Keep, DropKeep::Drop, Maps::Entries);
    proof_decl! { let ghost all = plan.formal(); }
    proof! {
        let those = members(a, froms, None);
        assert(those =~= seq![("input"@, a), ("columns"@, each_two(froms)), ("missing"@, DropKeep::Keep.formal()), ("empty"@, DropKeep::Drop.formal()), ("maps"@, Maps::Entries.formal())]);
        assert(is_node(all, "expand"@, those));
    }
    let plan = numbered(plan, &number, most, &kept);
    proof_decl! { let ghost d = plan.formal(); }
    let plan = plan.remapped(then, gone);
    let r = Table { plan, ..table };
    proof! {
        assert forall|x: Expand, rows: RowsSay|
            #![trigger is_kept(was, r, x, rows)]
            x == (Expand { index: x.index, ..*of }) && index_of(x) == text_of(place)
                && was.copies.keeps_none() && was.order@.len() == 0 && are_casts(
                casts,
                *of,
                rows,
                of.lists@.len(),
            ) implies is_kept(was, r, x, rows) by {
            let n = of.lists@.len();
            lemma_spread_columns_alone(known(was.columns@), *of, x, n);
            let y = if place is None {
                Expand { index: Some(number), ..x }
            } else {
                x
            };
            assert(numbered_as(x, y));
            let (counted, cut, made) = choose|
                counted: formal::Json,
                cut: formal::Json,
                made: Seq<(String, Term)>,
            |
                #[trigger] numbered_by(a, d, froms, number@, most, keeps, counted, cut, made);
            lemma_of_casts(*of, n, |k: int| hides_as(*of, k));
            assert forall|i: int| 0 <= i < n && is_cast(#[trigger] of.lists@[i]) implies ({
                let one = made[casts_in(*of, i as nat) as int];
                &&& one.0@ == name_of(of.lists@[i].0)
                &&& forall|z: means::Term| #[trigger]
                    says_term(one.1.formal(), z) ==> is_element_term(
                        z,
                        hides_as(*of, i),
                        number@,
                        name_of(of.lists@[i].0),
                    )
            }) by {
                let m = casts_in(*of, i as nat) as int;
                assert(made[m].0@ == keeps[m].1@);
            }
            assert(are_elements(made, *of, number@, n));
            lemma_kept_alone(*of, y, sets, froms, made, casts, number@, rows);
            lemma_same_hidden(*of, x, n);
            assert(gones.map_values(|s: String| s@) =~= gone_of(x));
            assert(kept_by(
                was.plan.formal(), r.plan.formal(), x, y, rows, sets, froms, made, casts, gones, a,
                counted, cut, d,
            ));
        }
    }
    r
}
