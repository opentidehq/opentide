//! `mv-expand` of columns by their names: the walk that is proved (#5243). What the proof is
//! said of is in `kql::spread`.
//!
//! Verus: pending #5243

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::esql::value::doubled;
use crate::esql::value::stored;
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::kql::cast::{
    are_casts, casts, lemma_cast_row, lemma_cast_text, lemma_no_cast_more, lemma_one_cast_more,
};
use crate::kql::convert::converted;
#[cfg(verus_keep_ghost)]
use crate::kql::frame::known;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::found;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::{loose, values::type_name};
use crate::kql::rows::{given, made};
#[cfg(verus_keep_ghost)]
use crate::kql::spread::{
    are_lists, are_pairs, index_of, is_list, is_spread, list_of as meant_list, makes, members,
    name_of, some_lists, spread_columns, spreads,
};
use crate::kql::tree::{Expand, Expr, Gives, Item, Says, Stands};
use crate::kql::types::{Table, Type};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{each_two, is_node};
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::profile::RowsSay;
use crate::words::{DropKeep, Maps};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;

#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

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
/// elements, where each is a `dynamic` column of the table by its name.
#[verus_spec(r =>
    ensures
        r is Some == are_lists(known(table.columns@), *of),
        r matches Some(pairs) ==> are_pairs(pairs@, *of),
)]
pub(super) fn lists_by_name(table: &Table, of: &Expand) -> Option<Vec<(String, String)>> {
    if of.copied || of.as_arrays || of.limit.is_some() || of.lists.is_empty() {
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
        pairs.push((stored(column), name.clone()));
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
    let element = Term::field(name, None);
    proof_decl! { let ghost field = element; }
    if to.is(Type::Unknown) {
        return element;
    }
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

/// A row for each element of these columns, and the number of each where the stage has a column
/// for it. Lists beside each other are read in step. A list of nothing gives no row, and a
/// column that is not there one. Then each element that is asked as a type is made that.
#[verus_spec(r =>
    requires
        are_pairs(pairs@, *of),
    ensures
        forall|rows: RowsSay| table.copies.keeps_none() && table.order@.len() == 0
            && #[trigger] are_casts(then@, *of, rows, of.lists@.len()) ==> is_spread(table, r, *of, rows),
)]
pub(super) fn spread(
    mut table: Table,
    of: &Expand,
    pairs: Vec<(String, String)>,
    then: Vec<(String, Term)>,
) -> Table {
    proof_decl! { let ghost was = table; }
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
    proof_decl! { let ghost (listed, from) = (pairs@, table.plan.formal()); }
    let plan = match &of.index {
        Some(index) => {
            table.set(index, Type::Long);
            table
                .plan
                .expand_numbered(pairs, index, DropKeep::Keep, DropKeep::Drop, Maps::Entries)
        }
        None => table
            .plan
            .expand(pairs, DropKeep::Keep, DropKeep::Drop, Maps::Entries),
    };
    proof! {
        let all = members(from, listed, index_of(*of));
        match &of.index {
            Some(index) => {
                assert(all =~= seq![("input"@, from), ("columns"@, each_two(listed)), ("index"@, formal::Json::Str(index@)), ("missing"@, DropKeep::Keep.formal()), ("empty"@, DropKeep::Drop.formal()), ("maps"@, Maps::Entries.formal())]);
            }
            None => {
                assert(all =~= seq![("input"@, from), ("columns"@, each_two(listed)), ("missing"@, DropKeep::Keep.formal()), ("empty"@, DropKeep::Drop.formal()), ("maps"@, Maps::Entries.formal())]);
            }
        }
        assert(is_node(plan.formal(), "expand"@, all));
    }
    let plan = if then.is_empty() {
        plan
    } else {
        plan.map(then)
    };
    proof! { assert(spreads(from, plan.formal(), listed, then@, *of)); }
    Table { plan, ..table }
}
