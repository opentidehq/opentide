//! `mv-expand` of columns by their names: the walk that is proved (#5243). What the proof is
//! said of is in `kql::spread`.
//!
//! Verus: pending #5243

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::beside::_VERUS_VERIFIED_first_free;
use super::beside::{add, first_free, names_of};
use super::cut::count_written;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Op, Plan, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::kql::beside::lemma_has_one_more;
#[cfg(verus_keep_ghost)]
use crate::kql::cast::{
    are_casts, casts, is_cast, lemma_cast_row, lemma_cast_text, lemma_no_cast_more,
    lemma_one_cast_more,
};
use crate::kql::convert::converted;
#[cfg(verus_keep_ghost)]
use crate::kql::cut::keeps_so_many;
#[cfg(verus_keep_ghost)]
use crate::kql::frame::known;
#[cfg(verus_keep_ghost)]
use crate::kql::limited::asks_before;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::found;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::expanded::{
    index_name, lemma_names_until, names_until, texts_of_own, with_names,
};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::rows::has_column;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::{loose, values::type_name};
use crate::kql::rows::{given, made};
#[cfg(verus_keep_ghost)]
use crate::kql::sourced::names_of_query;
#[cfg(verus_keep_ghost)]
use crate::kql::spread::{
    are_lists, are_pairs, are_plain_lists, index_of, is_filter, is_list, is_planned, is_spread,
    is_spread_plan, lemma_lists_alone, lemma_spread_columns_alone, list_of as meant_list, makes,
    members, name_of, some_lists, spread_columns, spreads, spreads_all, text_of, with_number,
};
use crate::kql::tree::{Expand, Expr, Gives, Item, Says, Stands};
use crate::kql::types::{Table, Type, type_in};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{each_two, is_node};
#[cfg(verus_keep_ghost)]
use crate::made::{compares, each};
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::profile::RowsSay;
use crate::words::{DropKeep, Maps, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;

/// The name of a list's column after the stage, and the column of the table that it is, where
/// the query writes no more than that.
#[verus_spec(r =>
    ensures
        r is Some == meant_list(*of) is Some,
        r matches Some((name, column)) ==> name@ == name_of(*of) && Some(column@) == meant_list(*of),
)]
fn list_by_name(of: &Item) -> Option<(&String, &String)> {
    match &of.gives {
        Gives::Named(name, Some(of)) => match column_by_name(of) {
            Some(column) => Some((name, column)),
            None => None,
        },
        Gives::Unnamed(of) => match column_by_name(of) {
            Some(column) => Some((column, column)),
            None => None,
        },
        _ => None,
    }
}

/// The column of the table that an expression is.
#[verus_spec(r =>
    ensures
        match r {
            Some(column) => of.says matches Says::Name(n) && n.stands is Nothing && n.text@ == column@,
            None => !(of.says matches Says::Name(n) && n.stands is Nothing),
        },
)]
fn column_by_name(of: &Expr) -> Option<&String> {
    match &of.says {
        Says::Name(one) if matches!(one.stands, Stands::Nothing) => Some(&one.text),
        _ => None,
    }
}

/// Each list with the column that it is, as a module has its name, and the name of its
/// elements, where each is a `dynamic` column of the table by its name, whatever type its
/// elements are asked as.
#[verus_spec(r =>
    ensures
        r is Some == are_lists(known(table.columns@), *of),
        r matches Some(pairs) ==> are_pairs(pairs@, *of),
)]
pub(super) fn columns_by_name(table: &Table, of: &Expand) -> Option<Vec<(String, String)>> {
    if of.copied || of.as_arrays || of.lists.is_empty() {
        return None;
    }
    let is_counted = match &of.limit {
        Some(n) => count_written(n).is_some(),
        None => true,
    };
    if !is_counted {
        return None;
    }
    let mut pairs: Vec<(String, String)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.lists@.len(),
            pairs@.len() == i,
            some_lists(known(table.columns@), *of, i as nat),
            forall|k: int| 0 <= k < i ==> makes(#[trigger] pairs@[k], of.lists@[k].0),
        decreases of.lists@.len() - i,
    ))]
    while i < of.lists.len() {
        let one = &of.lists[i];
        let is_known = !matches!(one.1, Some(Type::Unknown));
        #[expect(
            clippy::question_mark,
            reason = "the proof has a word to say before it returns"
        )]
        let Some((name, column)) = list_by_name(&one.0) else {
            proof! { assert(!is_list(known(table.columns@), of.lists@[i as int])); }
            return None;
        };
        let is_there = matches!(table.find(column), Some(Type::Dyn));
        if !is_known || !is_there {
            proof! { assert(!is_list(known(table.columns@), of.lists@[i as int])); }
            return None;
        }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= i < of.lists@.len(),
                pairs@.len() == i,
                name@ == name_of(of.lists@[i as int].0),
                forall|k: int| 0 <= k < i ==> makes(#[trigger] pairs@[k], of.lists@[k].0),
                forall|k: int| 0 <= k < j ==> name_of((#[trigger] of.lists@[k]).0) != name@,
            decreases i - j,
        ))]
        while j < i {
            proof! { assert(makes(pairs@[j as int], of.lists@[j as int].0)); }
            if pairs[j].1.as_str() == name.as_str() {
                return None;
            }
            j += 1;
        }
        proof_decl! { let ghost before = pairs@; }
        pairs.push((column.clone(), name.clone()));
        proof! {
            assert forall|k: int| 0 <= k < i + 1 implies makes(#[trigger] pairs@[k], of.lists@[k].0) by {
                if k < i {
                    assert(pairs@[k] == before[k]);
                }
            }
        }
        i += 1;
    }
    Some(pairs)
}

/// [`columns_by_name`] where no element is asked as a type.
#[verus_spec(r =>
    ensures
        r is Some == are_plain_lists(known(table.columns@), *of),
        r matches Some(pairs) ==> are_pairs(pairs@, *of),
)]
pub(super) fn lists_by_name(table: &Table, of: &Expand) -> Option<Vec<(String, String)>> {
    let pairs = columns_by_name(table, of)?;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.lists@.len(),
            are_lists(known(table.columns@), *of),
            forall|k: int| 0 <= k < i ==> !is_cast(#[trigger] of.lists@[k]),
        decreases of.lists@.len() - i,
    ))]
    while i < of.lists.len() {
        // The list of elements that are asked as a type is kept beside them (#6022).
        if matches!(of.lists[i].1, Some(to) if !to.is_loose()) {
            proof! { assert(is_cast(of.lists@[i as int])); }
            return None;
        }
        proof! { assert(is_list(known(table.columns@), of.lists@[i as int])); }
        i += 1;
    }
    Some(pairs)
}

/// The profile's row that says what an element is as a type, where that is no text.
#[verus_spec(r =>
    requires
        to != Type::Unknown,
    ensures
        r@ == "typeof::"@ + type_name(to),
)]
fn element_row(to: Type) -> &'static str {
    proof! {
        letters!("typeof::" "string" "int" "long" "real" "bool" "datetime" "timespan" "guid" "dynamic");
        letters!("typeof::string" "typeof::int" "typeof::long" "typeof::real" "typeof::bool" "typeof::datetime" "typeof::timespan" "typeof::guid" "typeof::dynamic");
    }
    let r = match to {
        Type::Str => "typeof::string",
        Type::Int => "typeof::int",
        Type::Long => "typeof::long",
        Type::Real => "typeof::real",
        Type::Bool => "typeof::bool",
        Type::Time => "typeof::datetime",
        Type::Span => "typeof::timespan",
        Type::Guid => "typeof::guid",
        Type::Dyn | Type::Unknown => "typeof::dynamic",
    };
    proof! { assert(r@ =~= "typeof::"@ + type_name(to)); }
    r
}

/// The element under a name as the type that `to typeof(…)` names. It is no conversion: a text
/// is no number, whatever it says.
#[verus_spec(r =>
    ensures
        !loose(to) ==> casts(profile.says().rows, r, name@, to),
)]
pub(super) fn element_as(profile: &Profile, name: &str, to: Type) -> Term {
    if to.is(Type::Unknown) {
        return Term::field(name, None);
    }
    // As it stands: a list of one is no number, and as a text it is a list.
    let element = Term::held(name, None);
    proof_decl! { let ghost field = element; }
    if to.is(Type::Str) {
        let r = converted(profile, element, Type::Dyn, to);
        proof! { lemma_cast_text(profile.says().rows, field, r, name@); }
        return r;
    }
    let all = vec![given(element)];
    proof_decl! { let ghost of = all@; }
    let r = made(profile, "conversion", element_row(to), all);
    proof! {
        if !loose(to) {
            lemma_cast_row(profile.says().rows, field, of, r, name@, to);
        }
    }
    r
}

/// The elements that are asked as a type, each as that.
#[verus_spec(r =>
    requires
        are_pairs(pairs@, *of),
    ensures
        are_casts(r@, *of, profile.says().rows, of.lists@.len()),
)]
pub(super) fn casts_of(
    profile: &Profile,
    of: &Expand,
    pairs: &[(String, String)],
) -> Vec<(String, Term)> {
    let mut then: Vec<(String, Term)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.lists@.len() == pairs@.len(),
            are_pairs(pairs@, *of),
            are_casts(then@, *of, profile.says().rows, i as nat),
        decreases of.lists@.len() - i,
    ))]
    while i < of.lists.len() {
        proof! { assert(makes(pairs@[i as int], of.lists@[i as int].0)); }
        proof_decl! { let ghost before = then@; }
        match of.lists[i].1 {
            Some(to) if !to.is_loose() => {
                let name = &pairs[i].1;
                then.push((name.clone(), element_as(profile, name, to)));
                proof! {
                    assert(then@.drop_last() =~= before);
                    lemma_one_cast_more(before, then@, *of, profile.says().rows, i as nat);
                }
            }
            _ => {
                proof! { lemma_no_cast_more(before, *of, profile.says().rows, i as nat); }
            }
        }
        i += 1;
    }
    then
}

/// The node of the stage: a row for each element of these columns, no more of a row than the
/// stage takes, and then each element that is asked as a type made that.
#[verus_spec(r =>
    requires
        are_pairs(pairs@, *of),
        of.limit is Some ==> keeps_so_many(of.limit) && place is Some,
    ensures
        forall|x: Expand, rows: RowsSay| x.lists == of.lists && index_of(x) == text_of(place)
            && x.limit == of.limit && are_casts(then@, *of, rows, of.lists@.len())
            ==> #[trigger] is_planned(plan.formal(), r.formal(), x, rows),
)]
fn planned(
    plan: Plan,
    of: &Expand,
    pairs: Vec<(String, String)>,
    place: Option<&String>,
    then: Vec<(String, Term)>,
) -> Plan {
    proof_decl! { let ghost (listed, from, casts, index) = (pairs@, plan.formal(), then@, text_of(place)); }
    let plan = match place {
        Some(index) => {
            plan.expand_numbered(pairs, index, DropKeep::Keep, DropKeep::Drop, Maps::Entries)
        }
        None => plan.expand(pairs, DropKeep::Keep, DropKeep::Drop, Maps::Entries),
    };
    proof_decl! { let ghost all = plan.formal(); }
    proof! {
        let those = members(from, listed, index);
        match place {
            Some(index) => {
                assert(those =~= seq![("input"@, from), ("columns"@, each_two(listed)), ("index"@, formal::Json::Str(index@)), ("missing"@, DropKeep::Keep.formal()), ("empty"@, DropKeep::Drop.formal()), ("maps"@, Maps::Entries.formal())]);
            }
            None => {
                assert(those =~= seq![("input"@, from), ("columns"@, each_two(listed)), ("missing"@, DropKeep::Keep.formal()), ("empty"@, DropKeep::Drop.formal()), ("maps"@, Maps::Entries.formal())]);
            }
        }
        assert(is_node(all, "expand"@, those));
    }
    let most = match &of.limit {
        Some(n) => count_written(n),
        None => None,
    };
    let plan = match (most, place) {
        (Some(most), Some(index)) => {
            let under = before(index, most);
            proof_decl! { let ghost test = under; }
            let plan = plan.filter(under);
            proof! { assert(is_filter(plan.formal(), all, test)); }
            plan
        }
        _ => plan,
    };
    proof_decl! { let ghost mid = plan.formal(); }
    let plan = if then.is_empty() {
        plan
    } else {
        plan.map(then)
    };
    proof! {
        assert forall|x: Expand, rows: RowsSay| x.lists == of.lists && index_of(x) == index
            && x.limit == of.limit && are_casts(casts, *of, rows, of.lists@.len())
            implies #[trigger] is_planned(from, plan.formal(), x, rows) by {
            assert(spreads_all(from, mid, listed, x));
            lemma_lists_alone(*of, x, listed, casts, rows);
            assert(spreads(from, plan.formal(), listed, casts, x));
        }
    }
    plan
}

/// Whether the number of an element is under a limit. A row that no list gave an element has the
/// number 0, so it stays unless the limit is 0.
#[verus_spec(r =>
    ensures
        asks_before(r, index@, most as i64),
)]
fn before(index: &str, most: u32) -> Predicate {
    let (number, limit) = (
        Term::field(index, None),
        Term::constant(Constant::Int(i64::from(most))),
    );
    proof_decl! { let ghost (x, c) = (number, limit); }
    let all = vec![limit];
    proof! { assert(all@ =~= seq![c]); }
    let r = Predicate::test(number, Op::Lt, all, Truth::True);
    proof! {
        assert(compares(r.formal(), x.formal(), Op::Lt, each(seq![c]), Truth::True.formal()));
    }
    r
}

/// Whether a list has this name.
#[verus_spec(r =>
    ensures
        r == exists|k: int| 0 <= k < pairs@.len() && (#[trigger] pairs@[k]).1@ == name@,
)]
pub(super) fn is_a_list(pairs: &[(String, String)], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pairs@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] pairs@[k]).1@ != name@,
        decreases pairs@.len() - i,
    ))]
    while i < pairs.len() {
        if pairs[i].1.as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

/// The name of the column of the elements' numbers, where the stage has one: the one that the
/// query writes, or where a column or a list has that, the first of it with 1, 2, … after it
/// that neither has. `columns` are the table's, and each pair has a list's name second.
///
/// The names are gathered only where the written one is taken.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with
        Ghost(after): Ghost<Seq<(Seq<char>, Type)>>,
    requires
        after.len() < u128::MAX,
        forall|name: Seq<char>| #[trigger] has_column(after, name) <==> has_column(
            known(columns@),
            name,
        ) || exists|k: int| 0 <= k < pairs@.len() && (#[trigger] pairs@[k]).1@ == name,
    ensures
        r is Some == index is Some,
        r matches Some(name) ==> name@ == index_name(after, index->0@),
))]
pub(super) fn number_name(
    columns: &[(String, Type)],
    pairs: &[(String, String)],
    index: Option<&String>,
) -> Option<String> {
    let index = index?;
    let on_table = type_in(columns, index).is_some();
    proof! { crate::kql::beside::lemma_found_has(known(columns@), index@); }
    if !on_table && !is_a_list(pairs, index) {
        return Some(index.clone());
    }
    let none: &[(String, Type)] = &[];
    let mut taken = names_of(columns, none);
    proof! { assert(known(columns@) + known(none@) =~= known(columns@)); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pairs@.len(),
            forall|name: Seq<char>| #[trigger] names_of_query(taken).contains(name) <==> has_column(
                known(columns@),
                name,
            ) || exists|k: int| 0 <= k < i && (#[trigger] pairs@[k]).1@ == name,
        decreases pairs@.len() - i,
    ))]
    while i < pairs.len() {
        add(&mut taken, &pairs[i].1);
        i += 1;
    }
    let free = {
        proof_with! { Ghost(after) }
        first_free(index, &taken)
    };
    Some(free)
}

/// The name that each list of an `mv-expand` or an `mv-apply` has after the stage. `own` is
/// what each list is written as or named by itself, if anything. The first list of a name
/// keeps it. A later one writes the same column where the stage `rewrites` (`mv-expand`) and
/// `columns`, the table's, have the name. Else it has the first of the name with 1, 2, …
/// after it that no column, list or `index` has, and a list of no name the first such
/// `Column`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r@.len() == own@.len(),
        forall|k: int| 0 <= k < own@.len() ==> (#[trigger] r@[k])@ == names_until(
            known(columns@),
            texts_of_own(own@),
            text_of(index),
            rewrites,
            own@.len(),
        ).0[k],
))]
#[expect(clippy::too_many_lines, reason = "most of it is the proof")]
pub(super) fn list_names(
    columns: &[(String, Type)],
    own: &[Option<String>],
    index: Option<&String>,
    rewrites: bool,
) -> Vec<String> {
    let none: &[(String, Type)] = &[];
    let mut taken = names_of(columns, none);
    proof_decl! {
        let ghost (table, texts) = (known(columns@), texts_of_own(own@));
        let ghost mut after: Seq<(Seq<char>, Type)> = table;
        assert(table + known(none@) =~= table);
        assert(texts.take(0) =~= Seq::<Option<Seq<char>>>::empty());
    }
    // The proof bounds the names that are taken by these.
    let (_count, _width) = (own.len(), columns.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= own@.len(),
            texts == texts_of_own(own@),
            table == known(columns@),
            after == with_names(table, texts.take(i as int)),
            after.len() <= table.len() + i,
            forall|name: Seq<char>| #[trigger] names_of_query(taken).contains(name) <==> has_column(
                after,
                name,
            ),
        decreases own@.len() - i,
    ))]
    while i < own.len() {
        proof! {
            assert(texts.take(i + 1).drop_last() =~= texts.take(i as int));
            assert(texts.take(i + 1).last() == texts[i as int]);
        }
        if let Some(name) = &own[i] {
            add(&mut taken, name);
            proof! {
                lemma_has_one_more(after, (name@, Type::Dyn));
                after = after.push((name@, Type::Dyn));
            }
        }
        i += 1;
    }
    proof! { assert(texts.take(i as int) =~= texts); }
    if let Some(name) = index {
        add(&mut taken, name);
        proof! {
            lemma_has_one_more(after, (name@, Type::Dyn));
            after = after.push((name@, Type::Dyn));
        }
    }
    let mut names: Vec<String> = Vec::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= own@.len(),
            names@.len() == n,
            texts == texts_of_own(own@),
            table == known(columns@),
            _count == own@.len(),
            _width == columns@.len(),
            after == names_until(table, texts, text_of(index), rewrites, n as nat).1,
            after.len() <= table.len() + own@.len() + 1 + n,
            forall|name: Seq<char>| #[trigger] names_of_query(taken).contains(name) <==> has_column(
                after,
                name,
            ),
            forall|k: int| 0 <= k < n ==> (#[trigger] names@[k])@ == names_until(
                table,
                texts,
                text_of(index),
                rewrites,
                n as nat,
            ).0[k],
        decreases own@.len() - n,
    ))]
    while n < own.len() {
        proof_decl! {
            let ghost before = names@;
            let ghost was = names_until(table, texts, text_of(index), rewrites, n as nat);
            assert(was.0.len() == n) by { lemma_names_until(table, texts, text_of(index), rewrites, n as nat); }
        }
        let kept = match &own[n] {
            Some(name) => {
                let first = is_first(own, n, name);
                proof! { crate::kql::beside::lemma_found_has(table, name@); }
                if first || (rewrites && type_in(columns, name).is_some()) {
                    Some(name)
                } else {
                    None
                }
            }
            None => None,
        };
        let name = match kept {
            Some(name) => name.clone(),
            None => {
                let base = match &own[n] {
                    Some(name) => name.as_str(),
                    None => "Column",
                };
                let new = {
                    proof_with! { Ghost(after) }
                    first_free(base, &taken)
                };
                add(&mut taken, &new);
                proof! {
                    lemma_has_one_more(after, (new@, Type::Dyn));
                    after = after.push((new@, Type::Dyn));
                }
                new
            }
        };
        names.push(name);
        n += 1;
        proof! {
            let now = names_until(table, texts, text_of(index), rewrites, n as nat);
            assert(now.0 =~= was.0.push(names@[n - 1]@));
            assert forall|k: int| 0 <= k < n implies (#[trigger] names@[k])@ == now.0[k] by {
                if k < n - 1 {
                    assert(names@[k] == before[k]);
                }
            }
        }
    }
    names
}

/// Whether no list before the `n`th is written as this name.
#[verus_spec(r =>
    requires
        n < own@.len(),
    ensures
        r == !texts_of_own(own@).take(n as int).contains(Some(name@)),
)]
fn is_first(own: &[Option<String>], n: usize, name: &str) -> bool {
    proof_decl! { let ghost texts = texts_of_own(own@); }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= n < own@.len(),
            texts == texts_of_own(own@),
            forall|k: int| 0 <= k < j ==> #[trigger] texts[k] != Some(name@),
        decreases n - j,
    ))]
    while j < n {
        match &own[j] {
            Some(other) if other.as_str() == name => {
                proof! { assert(texts.take(n as int)[j as int] == Some(name@)); }
                return false;
            }
            _ => {}
        }
        j += 1;
    }
    true
}

/// A row for each element of these columns, and the number of each where the stage has a column
/// for it, under `place` ([`number_name`]). Lists beside each other are read in step. A list of
/// nothing gives no row, and a column that is not there one. Then each element that is asked as a
/// type is made that.
///
/// A limit asks for the number of each element too. Where the stage has no column for it, it
/// stands in one of its own for that long.
#[verus_spec(r =>
    requires
        are_pairs(pairs@, *of),
        of.limit is Some ==> keeps_so_many(of.limit),
        place is Some == of.index is Some,
    ensures
        forall|x: Expand, rows: RowsSay| x == (Expand { index: x.index, ..*of }) && index_of(x)
            == text_of(place) && table.copies.keeps_none() && table.order@.len() == 0
            && are_casts(then@, *of, rows, of.lists@.len()) ==> #[trigger] is_spread(
            table,
            r,
            x,
            rows,
        ),
)]
pub(super) fn spread(
    mut table: Table,
    of: &Expand,
    pairs: Vec<(String, String)>,
    then: Vec<(String, Term)>,
    place: Option<&String>,
) -> Table {
    proof_decl! { let ghost (was, casts) = (table, then@); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pairs@.len() == of.lists@.len(),
            are_pairs(pairs@, *of),
            table == (Table { columns: table.columns, copies: table.copies, ..was }),
            was.copies.keeps_none() ==> table.copies.keeps_none(),
            known(table.columns@) == spread_columns(known(was.columns@), *of, i as nat),
        decreases pairs@.len() - i,
    ))]
    while i < pairs.len() {
        proof! { assert(makes(pairs@[i as int], of.lists@[i as int].0)); }
        let ty = match of.lists[i].1 {
            Some(to) => to,
            None => Type::Dyn,
        };
        table.set(&pairs[i].1, ty);
        i += 1;
    }
    if let Some(index) = place {
        table.set(index, Type::Long);
    }
    let plan = if of.limit.is_some() && place.is_none() {
        let hidden = "index::1".to_owned();
        proof_decl! { let ghost (h, from) = (hidden, table.plan.formal()); }
        let plan = planned(table.plan, of, pairs, Some(&hidden), then);
        proof_decl! { let ghost all = plan.formal(); }
        let gone = vec![hidden];
        proof! { assert(gone@ =~= seq![h]); }
        let plan = plan.without(gone);
        proof! {
            assert forall|rows: RowsSay| #[trigger] are_casts(casts, *of, rows, of.lists@.len())
                implies is_spread_plan(from, plan.formal(), *of, rows) by {
                assert(is_planned(from, all, with_number(*of, h), rows));
            }
        }
        plan
    } else {
        proof_decl! { let ghost from = table.plan.formal(); }
        let plan = planned(table.plan, of, pairs, place, then);
        proof! {
            assert forall|x: Expand, rows: RowsSay|
                #![trigger is_spread_plan(from, plan.formal(), x, rows)]
                x == (Expand { index: x.index, ..*of }) && index_of(x) == text_of(place)
                    && are_casts(casts, *of, rows, of.lists@.len()) implies is_spread_plan(
                from,
                plan.formal(),
                x,
                rows,
            ) by {
                assert(is_planned(from, plan.formal(), x, rows));
            }
        }
        plan
    };
    let r = Table { plan, ..table };
    proof! {
        assert forall|x: Expand, rows: RowsSay|
            #![trigger is_spread(was, r, x, rows)]
            x == (Expand { index: x.index, ..*of }) && index_of(x) == text_of(place)
                && was.copies.keeps_none() && was.order@.len() == 0 && are_casts(
                casts,
                *of,
                rows,
                of.lists@.len(),
            ) implies is_spread(was, r, x, rows) by {
            lemma_spread_columns_alone(known(was.columns@), *of, x, of.lists@.len());
            if place is None {
                assert(x == *of);
            }
        }
    }
    r
}

#[cfg(test)]
mod tests {
    use super::{Type, list_names, number_name};

    /// The name of the number that the query calls `index`, of a table of these columns with
    /// lists of these names.
    fn number(columns: &[&str], lists: &[&str], index: &str) -> Option<String> {
        let columns: Vec<_> = columns
            .iter()
            .map(|name| ((*name).to_owned(), Type::Long))
            .collect();
        let lists: Vec<_> = lists
            .iter()
            .map(|name| (String::new(), (*name).to_owned()))
            .collect();
        number_name(&columns, &lists, Some(&index.to_owned()))
    }

    #[test]
    fn two_lists_have_one_name_only_where_the_table_has_it() {
        // The columns, the lists' own names, the index, and the names of the lists of
        // `mv-expand` and of `mv-apply`.
        type Case = (
            &'static [&'static str],
            &'static [Option<&'static str>],
            Option<&'static str>,
            &'static [&'static str],
            &'static [&'static str],
        );
        let cases: &[Case] = &[
            (
                &["a"],
                &[Some("x"), Some("x")],
                None,
                &["x", "x1"],
                &["x", "x1"],
            ),
            (
                &["x"],
                &[Some("x"), Some("x")],
                None,
                &["x", "x"],
                &["x", "x1"],
            ),
            (
                &["x1"],
                &[Some("x"), Some("x")],
                None,
                &["x", "x2"],
                &["x", "x2"],
            ),
            (
                &[],
                &[Some("x"), Some("x"), Some("x1")],
                None,
                &["x", "x2", "x1"],
                &["x", "x2", "x1"],
            ),
            (
                &[],
                &[Some("x"), Some("x"), Some("x")],
                None,
                &["x", "x1", "x2"],
                &["x", "x1", "x2"],
            ),
            (
                &[],
                &[Some("x"), Some("x")],
                Some("x1"),
                &["x", "x2"],
                &["x", "x2"],
            ),
            (&[], &[Some("x"), Some("X")], None, &["x", "X"], &["x", "X"]),
            (
                &["Column1"],
                &[None, None],
                None,
                &["Column2", "Column3"],
                &["Column2", "Column3"],
            ),
            (
                &[],
                &[None, Some("Column1")],
                None,
                &["Column2", "Column1"],
                &["Column2", "Column1"],
            ),
            (&[], &[None], Some("Column1"), &["Column2"], &["Column2"]),
        ];
        for &(columns, own, index, expanded, applied) in cases {
            let columns: Vec<_> = columns
                .iter()
                .map(|name| ((*name).to_owned(), Type::Long))
                .collect();
            let own: Vec<_> = own.iter().map(|name| name.map(str::to_owned)).collect();
            let index = index.map(str::to_owned);
            let names = |rewrites| list_names(&columns, &own, index.as_ref(), rewrites);
            assert_eq!(names(true), expanded, "mv-expand {columns:?} {own:?}");
            assert_eq!(names(false), applied, "mv-apply {columns:?} {own:?}");
        }
    }

    #[test]
    fn the_number_has_the_first_name_that_nothing_has() {
        for (columns, lists, index, name) in [
            (&["s", "k"][..], &["x"][..], "i", "i"),
            (&["s", "k"], &["x"], "k", "k1"),
            (&["s", "k", "k1"], &["x"], "k", "k2"),
            (&["s", "k", "k2"], &["x"], "k", "k1"),
            (&["s"], &["x"], "x", "x1"),
            (&["s", "k"], &["k1"], "k", "k2"),
            (&["s"], &["k", "k1"], "k", "k2"),
            (&["x"], &["x", "x1"], "x1", "x11"),
            (&["s", "K"], &["x"], "k", "k"),
        ] {
            assert_eq!(
                number(columns, lists, index).as_deref(),
                Some(name),
                "{columns:?} {lists:?} {index}"
            );
        }
        assert_eq!(number_name(&[], &[], None), None);
    }
}
