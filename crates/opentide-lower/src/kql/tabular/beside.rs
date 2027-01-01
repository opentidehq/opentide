//! The columns of both sides of a `join`: their names, and the plan that makes them so.
//!
//! Proved are the names, as KQL gives them ([`crate::kql::naming`]), and the plan
//! ([`crate::kql::abreast`]).
//!
//! Verus: pending #5243

use super::sources::writes;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{From, Keys, Limit, Order, Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::kql::abreast::{firsts_of, is_joined, is_one, is_one_of_each, is_side_by_side};
#[cfg(verus_keep_ghost)]
use crate::kql::beside::{
    hidden, left_out, lemma_few_taken, lemma_found_has, lemma_has_one_more, lemma_numbered,
};
#[cfg(verus_keep_ghost)]
use crate::kql::frame::known;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::joined::{Kind, keeps_one, kind_of, numbered};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::rows::{has_column, number_text};
#[cfg(verus_keep_ghost)]
use crate::kql::naming::{gone_names, named_until, new_names, texts_of};
#[cfg(verus_keep_ghost)]
use crate::kql::paired::word_beside;
#[cfg(verus_keep_ghost)]
use crate::kql::sourced::names_of_query;
use crate::kql::tree::Join;
use crate::kql::types::{Type, type_in};
#[cfg(verus_keep_ghost)]
use crate::made::each;
use crate::words::{JoinKind, MissingKey};
use std::collections::BTreeSet;
use std::rc::Rc;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The names of some columns and of some others.
// unproved(library): a set of the standard library
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        forall|name: Seq<char>| #[trigger] names_of_query(r).contains(name) <==> has_column(
            known(left@) + known(right@),
            name,
        ),
)]
pub(super) fn names_of(left: &[(String, Type)], right: &[(String, Type)]) -> BTreeSet<String> {
    left.iter()
        .chain(right)
        .map(|(name, _)| name.clone())
        .collect()
}

/// One name more.
// unproved(library): a set of the standard library
#[verus_verify(external_body)]
#[verus_spec(
    ensures
        names_of_query(*final(names)) == names_of_query(*old(names)).insert(name@),
)]
pub(super) fn add(names: &mut BTreeSet<String>, name: &str) {
    names.insert(name.to_owned());
}

/// The same of names that others may hold: theirs stay.
// unproved(library): a set of the standard library
#[verus_verify(external_body)]
#[verus_spec(
    ensures
        names_of_query(**final(names)) == names_of_query(**old(names)).insert(name@),
)]
pub(super) fn add_shared(names: &mut Rc<BTreeSet<String>>, name: &str) {
    add(Rc::make_mut(names), name);
}

/// A name with a number after it.
// unproved(library): a number as a text
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == name@ + number_text(n as nat),
)]
pub(in crate::kql) fn with_number(name: &str, n: u128) -> String {
    format!("{name}{n}")
}

/// A name of the lowering's own for a column that goes again.
// unproved(library): two texts as one
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == hidden(name@),
)]
fn as_hidden(name: &str) -> String {
    format!("key::{name}")
}

/// A name with the first number, from 1, that makes it one nobody has.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with
        Ghost(columns): Ghost<Seq<(Seq<char>, Type)>>,
    requires
        columns.len() < u128::MAX,
        forall|x: Seq<char>| #[trigger] names_of_query(*taken).contains(x) <==> has_column(columns, x),
    ensures
        r@ == numbered(columns, name@, 1, columns.len() + 1),
))]
pub(super) fn first_free(name: &str, taken: &BTreeSet<String>) -> String {
    let mut n: u128 = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= n <= columns.len() + 1,
            columns.len() < u128::MAX,
            forall|x: Seq<char>| #[trigger]
                names_of_query(*taken).contains(x) <==> has_column(columns, x),
            forall|i: nat| 1 <= i < n ==> has_column(columns, name@ + #[trigger] number_text(i)),
        decreases columns.len() + 1 - n,
    ))]
    loop {
        let one = with_number(name, n);
        if !writes(taken, &one) {
            proof! { lemma_numbered(columns, name@, 1, columns.len() + 1, n as nat); }
            return one;
        }
        proof! { lemma_few_taken(columns, name@, (n + 1) as nat); }
        n += 1;
    }
}

/// Whether the right column of a name is a key, and whether it is one with the left column of
/// the same name.
#[verus_spec(r =>
    ensures
        r.0 == left_out(texts_of(same@), true, name@),
        r.1 == texts_of(same@).contains((name@, name@)),
)]
fn as_key(same: &[(String, String)], name: &str) -> (bool, bool) {
    let (mut key, mut own) = (false, false);
    let mut i = 0;
    proof_decl! { let ghost pairs = texts_of(same@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= same@.len(),
            pairs == texts_of(same@),
            key == exists|k: int| 0 <= k < i && (#[trigger] pairs[k]).1 == name@,
            own == exists|k: int| 0 <= k < i && #[trigger] pairs[k] == (name@, name@),
        decreases same@.len() - i,
    ))]
    while i < same.len() {
        let (left, right) = &same[i];
        proof! { assert(pairs[i as int] == (left@, right@)); }
        if right.as_str() == name {
            key = true;
            if left.as_str() == name {
                own = true;
            }
        }
        i += 1;
    }
    (key, own)
}

/// What a `join` makes of its right side's columns.
#[verus_verify]
pub(super) struct Beside {
    /// All columns after it, the left's first.
    pub(super) columns: Vec<(String, Type)>,
    /// New names of the right's.
    pub(super) names: Vec<(String, String)>,
    /// The columns that go again, by their names after it: of `lookup`, the right's keys.
    pub(super) gone: Vec<String>,
}

/// The columns after a `join` by these pairs.
#[verus_spec(r =>
    ensures
        known(r.columns@) == known(left@) + named_until(
            known(left@), known(right@), texts_of(same@), looks_up, right@.len(),
        ),
        texts_of(r.names@) == new_names(
            known(left@), known(right@), texts_of(same@), looks_up, right@.len(),
        ),
        r.gone@.map_values(|n: String| n@) == gone_names(
            known(left@), known(right@), texts_of(same@), looks_up, right@.len(),
        ),
)]
pub(super) fn beside(
    left: Vec<(String, Type)>,
    right: Vec<(String, Type)>,
    same: &[(String, String)],
    looks_up: bool,
) -> Beside {
    proof_decl! {
        let ghost (l, r, pairs) = (known(left@), known(right@), texts_of(same@));
    }
    // The names in use, as a set: `n` joins of one table try `n` names for each of its
    // columns. A name of the right's own counts wherever it stands: beside `a`, its `a` and
    // `a1` are `a2` and `a1`, as measured.
    let mut taken = names_of(&left, &right);
    let mut more: Vec<(String, Type)> = Vec::new();
    let mut names: Vec<(String, String)> = Vec::new();
    let mut gone: Vec<String> = Vec::new();
    let mut i = 0;
    proof! {
        assert(known(more@) =~= Seq::empty());
        assert(texts_of(names@) =~= Seq::empty());
        assert(gone@.map_values(|n: String| n@) =~= Seq::empty());
        assert(l + r + known(more@) =~= l + r);
        vstd::std_specs::vec::axiom_spec_len(&left);
        vstd::std_specs::vec::axiom_spec_len(&right);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= right@.len() <= usize::MAX,
            left@.len() <= usize::MAX,
            l == known(left@),
            r == known(right@),
            pairs == texts_of(same@),
            more@.len() <= i,
            known(more@) == named_until(l, r, pairs, looks_up, i as nat),
            texts_of(names@) == new_names(l, r, pairs, looks_up, i as nat),
            gone@.map_values(|n: String| n@) == gone_names(l, r, pairs, looks_up, i as nat),
            forall|x: Seq<char>| #[trigger]
                names_of_query(taken).contains(x) <==> has_column(l + r + known(more@), x),
        decreases right@.len() - i,
    ))]
    while i < right.len() {
        let (name, ty) = &right[i];
        proof_decl! { let ghost (before, old_names, old_gone) = (more@, names@, gone@); }
        let on_left = type_in(&left, name).is_some();
        let (key, own) = as_key(same, name);
        proof! {
            assert(r[i as int] == (name@, *ty));
            lemma_found_has(l, name@);
        }
        if looks_up && key {
            if !on_left {
                gone.push(name.clone());
            } else if !own {
                let hidden = as_hidden(name);
                gone.push(hidden.clone());
                names.push((name.clone(), hidden));
            }
        } else {
            let new = if on_left {
                let new = {
                    proof_with! { Ghost(l + r + known(more@)) }
                    first_free(name, &taken)
                };
                names.push((name.clone(), new.clone()));
                new
            } else {
                name.clone()
            };
            add(&mut taken, &new);
            proof! { lemma_has_one_more(l + r + known(before), (new@, *ty)); }
            more.push((new, *ty));
        }
        proof! {
            assert(texts_of(names@) =~= new_names(l, r, pairs, looks_up, (i + 1) as nat));
            assert(known(more@) =~= named_until(l, r, pairs, looks_up, (i + 1) as nat));
            assert(gone@.map_values(|n: String| n@)
                =~= gone_names(l, r, pairs, looks_up, (i + 1) as nat));
            if more@.len() > before.len() {
                assert(l + r + known(more@) =~= (l + r + known(before)).push(known(more@).last()));
            }
        }
        i += 1;
    }
    let mut columns = left;
    proof! { assert(known(left@ + more@) =~= l + known(more@)); }
    columns.append(&mut more);
    Beside {
        columns,
        names,
        gone,
    }
}

/// The plan of a `join` with the columns of both sides: of the left rows one for each key
/// where `one` says so, then the `join`, then without the columns that go.
#[verus_spec(r =>
    requires
        keys@.len() > 0,
        by.1 matches Some(n) ==> is_one(n.formal()),
    ensures
        forall|kind: Kind|
            by.0 == word_beside(kind) && (by.1 is Some) == (kind is InnerUnique)
                ==> #[trigger] is_side_by_side(
                r.formal(), kind, left.formal(), right.formal(), keys@, names@, gone@,
            ),
)]
pub(super) fn side_by_side(
    by: (JoinKind, Option<Limit<u32>>),
    left: Plan,
    right: Plan,
    keys: Vec<(Term, Term)>,
    names: Vec<(String, String)>,
    gone: Vec<String>,
) -> Plan {
    proof_decl! {
        let ghost (ours, theirs, said, new, out) =
            (left.formal(), right.formal(), keys@, names@, gone@);
    }
    let (join, one) = by;
    let left = match one {
        // Of the left rows with one key, the engine keeps one.
        Some(one) => {
            let per = firsts(&keys);
            proof_decl! { let ghost n = one.formal(); }
            let order = Order(Vec::new());
            proof! { assert(order.formal()->List_0 =~= Seq::empty()); }
            let some = left.keep(one, Keys::by(per, MissingKey::Same), order);
            proof! {
                assert(is_one(n));
                assert(is_one_of_each(some.formal(), ours, firsts_of(said)));
            }
            some
        }
        None => left,
    };
    proof_decl! { let ghost lefts = left.formal(); }
    let plan = Plan::join(join, left, right, Keys::by(keys, MissingKey::Same));
    let plan = if names.is_empty() {
        plan
    } else {
        plan.renamed(names)
    };
    proof_decl! { let ghost joined = plan.formal(); }
    let r = if gone.is_empty() {
        plan
    } else {
        plan.without(gone)
    };
    proof! {
        assert forall|kind: Kind|
            by.0 == word_beside(kind) && (by.1 is Some) == (kind is InnerUnique)
                implies #[trigger] is_side_by_side(r.formal(), kind, ours, theirs, said, new, out) by {
            assert(is_joined(joined, kind, lefts, theirs, said, new));
        }
    }
    r
}

/// The left one of each two keys.
#[verus_spec(r =>
    ensures
        r@.len() == keys@.len(),
        each(r@) == each(firsts_of(keys@)),
)]
fn firsts(keys: &[(Term, Term)]) -> Vec<Term> {
    let mut per: Vec<Term> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            per@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] per@[k]).formal() == keys@[k].0.formal(),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        per.push(keys[i].0.again());
        i += 1;
    }
    proof! { assert(each(per@)->List_0 =~= each(firsts_of(keys@))->List_0); }
    per
}

/// The kind of a `join` that gives the columns of both sides: the module's, and where it keeps
/// one left row for each key, that limit. None of another kind, or one that Kusto refuses.
#[verus_spec(r =>
    ensures
        match r {
            Some((join, one)) => kind_of(*of) matches Some(kind) && !keeps_one(kind)
                && join == word_beside(kind) && (one is Some) == (kind is InnerUnique) && (
                one matches Some(n) ==> is_one(n.formal())) && (of.looks_up ==> !(
                kind is RightOuter) && !(kind is FullOuter)),
            None => !(kind_of(*of) matches Some(kind) && !keeps_one(kind)),
        },
)]
pub(super) fn gives_both(of: &Join) -> Option<(JoinKind, Option<Limit<u32>>)> {
    let Some(kind) = &of.kind else {
        return if of.looks_up {
            Some((JoinKind::Left, None))
        } else {
            Some((JoinKind::Inner, Some(Limit::by(From::Default, 1))))
        };
    };
    let kind = kind.as_str();
    proof! {
        letters!["leftouter" "inner" "innerunique" "rightouter" "fullouter" "leftsemi" "leftanti" "anti" "leftantisemi" "rightsemi" "rightanti" "rightantisemi"];
    }
    if kind == "leftouter" {
        Some((JoinKind::Left, None))
    } else if kind == "inner" {
        Some((JoinKind::Inner, None))
    } else if of.looks_up {
        None
    } else if kind == "innerunique" {
        Some((JoinKind::Inner, Some(Limit::stated(1))))
    } else if kind == "rightouter" {
        Some((JoinKind::Right, None))
    } else if kind == "fullouter" {
        Some((JoinKind::Full, None))
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::{Rc, Type, add, add_shared, as_hidden, beside, names_of, with_number};

    fn columns(names: &[&str]) -> Vec<(String, Type)> {
        names.iter().map(|n| ((*n).to_owned(), Type::Str)).collect()
    }

    #[test]
    fn the_names_of_two_sides_are_those_of_either_and_one_more_is_added() {
        let mut names = names_of(&columns(&["a", "b"]), &columns(&["b", "c"]));
        assert_eq!(names.iter().collect::<Vec<_>>(), ["a", "b", "c"]);
        add(&mut names, "d");
        add(&mut names, "a");
        assert_eq!(names.iter().collect::<Vec<_>>(), ["a", "b", "c", "d"]);
    }

    #[test]
    fn a_name_added_to_shared_names_is_not_added_for_who_else_has_them() {
        let mut names = Rc::new(names_of(&columns(&["a"]), &[]));
        let theirs = Rc::clone(&names);
        add_shared(&mut names, "b");
        assert_eq!(names.iter().collect::<Vec<_>>(), ["a", "b"]);
        assert_eq!(theirs.iter().collect::<Vec<_>>(), ["a"]);
    }

    #[test]
    fn a_number_is_written_after_a_name_in_decimal() {
        assert_eq!(with_number("a", 1), "a1");
        assert_eq!(with_number("a", 10), "a10");
        assert_eq!(with_number("", 0), "0");
    }

    #[test]
    fn a_column_that_goes_again_has_a_name_of_the_lowerings_own() {
        assert_eq!(as_hidden("a"), "key::a");
    }

    /// As measured: the `a` of the right side passes over the `a1` that the right side has.
    #[test]
    fn a_right_column_takes_the_first_number_that_neither_side_has() {
        let pair = [("k".to_owned(), "k".to_owned())];
        let made = beside(
            columns(&["k", "a"]),
            columns(&["k", "a", "a1"]),
            &pair,
            false,
        );
        let names: Vec<&str> = made.columns.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(names, ["k", "a", "k1", "a2", "a1"]);
        assert!(made.gone.is_empty());
        let made = beside(columns(&["k", "a"]), columns(&["k", "a"]), &pair, true);
        let names: Vec<&str> = made.columns.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(names, ["k", "a", "a1"]);
    }
}
