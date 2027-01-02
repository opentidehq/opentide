//! `mv-expand` of lists that the query computes: the walk that is proved (#5243). What the
//! proof is said of is in `kql::computed` and `kql::computed_plan`.
//!
//! Verus: pending #5243
use vstd::prelude::*;

use super::cut::count_written;
#[cfg(verus_keep_ghost)]
use super::lists::_VERUS_VERIFIED_number_name;
use super::lists::{casts_of, number_name, spread};
use super::sources::same_names;
#[cfg(verus_keep_ghost)]
use crate::esql::value::doubled;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Term};
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::applied_plan::is_whole_value;
#[cfg(verus_keep_ghost)]
use crate::kql::beside::lemma_found_has;
#[cfg(verus_keep_ghost)]
use crate::kql::computed::{
    all_hidden, are_computed as meant_computed, as_list, gives_texts as meant_texts, hides_as,
    is_computed, lemma_as_list, may_keep as may, reads_hidden, some_computed,
};
#[cfg(verus_keep_ghost)]
use crate::kql::computed_plan::{computed_values, is_listed, sets_lists};
#[cfg(verus_keep_ghost)]
use crate::kql::cut::{keeps_so_many, written_count};
#[cfg(verus_keep_ghost)]
use crate::kql::frame::{known, lemma_one_more_term, walks_terms};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::found;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::rows::has_column;
#[cfg(verus_keep_ghost)]
use crate::kql::placed::{lemma_computed_placed, lemma_resolved, lemma_spread_names, resolved};
use crate::kql::scalar::Row;
#[cfg(verus_keep_ghost)]
use crate::kql::spread::{
    are_pairs, index_of, is_spread, limit_of, list_of, makes, name_of, spread_columns,
};
#[cfg(verus_keep_ghost)]
use crate::kql::staged::walks_stage;
use crate::kql::tree::{Argument, Call, Expand, Expr, Gives, Item, Literal, Name, Says, Stands};
#[cfg(verus_keep_ghost)]
use crate::kql::tree::{Does, Stage};
use crate::kql::types::{Table, Type};

/// Whether an expression may come to a column that has lists: a name, or a call that is given
/// one, but for `split`, which makes a list of its own. Set in another column, a list of one in
/// it would be its element. A member or an element of a `dynamic` is no column.
#[verus_spec(r =>
    ensures
        r == may(known(table.columns@), *of),
    decreases *of,
)]
fn may_keep(table: &Table, of: &Expr) -> bool {
    match &of.says {
        Says::Name(one) => {
            if !matches!(one.stands, Stands::Nothing) {
                return true;
            }
            match table.find(&one.text) {
                Some(ty) => ty.is_loose(),
                None => true,
            }
        }
        Says::Plus(of) => may_keep(table, of),
        Says::Call(call) => {
            let of_the_query = !matches!(call.stands, Stands::Nothing);
            let by_name =
                call.name.as_str() == "column_ifexists" || call.name.as_str() == "columnifexists";
            if of_the_query || by_name || call.args.is_empty() {
                return true;
            }
            call.name.as_str() != "split" && some_may_keep(table, &call.args)
        }
        Says::Dynamic(_)
        | Says::Literal(_)
        | Says::All(_)
        | Says::Any(_)
        | Says::Not(_)
        | Says::Compare(..)
        | Says::Between(..)
        | Says::Chain(..)
        | Says::Minus(_)
        | Says::Member(..)
        | Says::Index(..) => false,
        _ => true,
    }
}

/// Whether some argument may come to one, or is no value.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < of@.len() && match #[trigger] of@[i] {
            Argument::Of(a) => may(known(table.columns@), a),
            _ => true,
        },
    decreases of@,
)]
fn some_may_keep(table: &Table, of: &[Argument]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            forall|j: int| 0 <= j < i ==> (#[trigger] of@[j] matches Argument::Of(a) && !may(known(table.columns@), a)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! { let ghost one = of@[i as int]; }
        match &of[i] {
            Argument::Of(value) => {
                proof! { assert(one == Argument::Of(*value)); }
                if may_keep(table, value) {
                    return true;
                }
            }
            _ => return true,
        }
        i += 1;
    }
    false
}

/// The name and the value of a list that has both.
#[verus_spec(r =>
    ensures
        match r {
            Some((name, value)) => of.gives matches Gives::Named(n, Some(e)) && n@ == name@ && e == *value,
            None => !(of.gives matches Gives::Named(_, Some(_))),
        },
)]
fn named_value(of: &Item) -> Option<(&String, &Expr)> {
    match &of.gives {
        Gives::Named(name, Some(value)) => Some((name, value)),
        _ => None,
    }
}

/// Whether the elements of a value are texts: those of a `split`.
#[verus_spec(r =>
    ensures
        r == meant_texts(*of),
)]
fn gives_texts(of: &Expr) -> bool {
    match &of.says {
        Says::Call(call) => matches!(call.stands, Stands::Nothing) && call.name.as_str() == "split",
        _ => false,
    }
}

/// Whether each list is computed, has a name of its own, and is no column itself.
#[verus_spec(r =>
    ensures
        r == meant_computed(known(table.columns@), *of),
)]
pub(super) fn are_computed(table: &Table, of: &Expand) -> bool {
    if of.copied || of.as_arrays || of.lists.is_empty() {
        return false;
    }
    let is_counted = match &of.limit {
        Some(n) => count_written(n).is_some(),
        None => true,
    };
    if !is_counted {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.lists@.len(),
            some_computed(known(table.columns@), *of, i as nat),
        decreases of.lists@.len() - i,
    ))]
    while i < of.lists.len() {
        let one = &of.lists[i];
        let Some((name, value)) = named_value(&one.0) else {
            proof! { assert(!is_computed(known(table.columns@), of.lists@[i as int])); }
            return false;
        };
        // No element that is asked as a type may be a list of one (#6022).
        let is_told = match one.1 {
            None | Some(Type::Dyn) => true,
            Some(Type::Unknown) => false,
            Some(_) => gives_texts(value),
        };
        if !is_told || may_keep(table, value) {
            proof! { assert(!is_computed(known(table.columns@), of.lists@[i as int])); }
            return false;
        }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= i < of.lists@.len(),
                some_computed(known(table.columns@), *of, i as nat),
                name@ == name_of(of.lists@[i as int].0),
                forall|k: int| 0 <= k < j ==> name_of((#[trigger] of.lists@[k]).0) != name@,
            decreases i - j,
        ))]
        while j < i {
            proof! { assert(is_computed(known(table.columns@), of.lists@[j as int])); }
            let Some((other, _)) = named_value(&of.lists[j].0) else {
                return false;
            };
            if other.as_str() == name.as_str() {
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    true
}

/// Whether the one list of an `mv-apply` is a value that stands for all of it, which is then
/// expanded as `mv-expand` expands a computed list ([`is_whole_value`]).
#[verus_spec(r =>
    ensures
        r == (meant_computed(known(table.columns@), *of) && is_whole_value(
            known(table.columns@),
            *of,
        ) && !table.open),
)]
pub(super) fn whole_value(table: &Table, of: &Expand) -> bool {
    if table.open || of.lists.len() != 1 || of.lists[0].1.is_some() {
        return false;
    }
    if of.index.is_some() || of.limit.is_some() || !are_computed(table, of) {
        return false;
    }
    let Some((name, value)) = named_value(&of.lists[0].0) else {
        return false;
    };
    let is_whole = match &value.says {
        Says::Member(..) | Says::Index(..) => true,
        Says::Call(call) => {
            matches!(call.stands, Stands::Nothing)
                && (call.name.as_str() == "split" || reads_a_text(table, call))
        }
        _ => false,
    };
    let hidden = as_hidden(name);
    let taken = table.find(&hidden).is_some();
    proof! { lemma_found_has(known(table.columns@), as_list(name@)); }
    is_whole && !taken
}

/// Whether a call reads one `string` column, by its name, as JSON.
#[verus_spec(r =>
    ensures
        r == ({
            &&& call.name@ == "parse_json"@ || call.name@ == "todynamic"@ || call.name@
                == "parsejson"@
            &&& call.args@.len() == 1
            &&& call.args@[0] matches Argument::Of(a) && a.says matches Says::Name(n)
                && n.stands is Nothing && found(known(table.columns@), n.text@) == Some(Type::Str)
        }),
)]
fn reads_a_text(table: &Table, call: &Call) -> bool {
    let is_parse = call.name.as_str() == "parse_json"
        || call.name.as_str() == "todynamic"
        || call.name.as_str() == "parsejson";
    if !is_parse || call.args.len() != 1 {
        return false;
    }
    let Argument::Of(value) = &call.args[0] else {
        return false;
    };
    let Says::Name(one) = &value.says else {
        return false;
    };
    matches!(one.stands, Stands::Nothing) && matches!(table.find(&one.text), Some(Type::Str))
}

/// Whether they are such lists, and no column is called as one that a list is set in, which
/// would go with it.
#[verus_spec(r =>
    ensures
        r ==> meant_computed(known(table.columns@), *of),
        meant_computed(known(table.columns@), *of) && (forall|k: int|
            0 <= k < of.lists@.len() ==> !has_column(
                known(table.columns@),
                #[trigger] hides_as(*of, k),
            )) ==> r,
)]
pub(super) fn are_computed_apart(table: &Table, of: &Expand) -> bool {
    if !are_computed(table, of) {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.lists@.len(),
            meant_computed(known(table.columns@), *of),
        decreases of.lists@.len() - i,
    ))]
    while i < of.lists.len() {
        proof! { assert(is_computed(known(table.columns@), of.lists@[i as int])); }
        if let Some((name, _)) = named_value(&of.lists[i].0) {
            let hidden = as_hidden(name);
            proof! {
                lemma_found_has(known(table.columns@), as_list(name@));
                assert(hides_as(*of, i as int) == as_list(name@));
            }
            if table.find(&hidden).is_some() {
                return false;
            }
        }
        i += 1;
    }
    true
}

/// The name of the column that has a list until its elements are out.
// unproved(library): two texts as one
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == as_list(name@),
)]
pub(super) fn as_hidden(name: &str) -> String {
    format!("list::{name}")
}

/// An item that gives a column, by its name, this one.
#[verus_spec(r =>
    ensures
        r.gives is Named,
        name_of(r) == name@,
        list_of(r) == Some(column@),
)]
pub(super) fn column_as(of: &Item, name: &str, column: &str) -> Item {
    let says = Says::Name(Name {
        text: column.to_owned(),
        at: of.at,
        stands: Stands::Nothing,
    });
    let value = Expr {
        at: of.at,
        outer: of.at,
        says,
    };
    Item {
        at: of.at,
        gives: Gives::Named(name.to_owned(), Some(value)),
    }
}

/// The same count, as the query would write it.
#[verus_spec(r =>
    requires
        keeps_so_many(Some(*of)),
    ensures
        r is Some && keeps_so_many(r) && written_count(r->0) == written_count(*of),
)]
fn same_count(of: &Expr) -> Option<Expr> {
    let n = count_written(of)?;
    Some(Expr {
        at: of.at,
        outer: of.at,
        says: Says::Literal(Literal {
            value: Some((Constant::Int(i64::from(n)), Type::Long)),
            key: String::new(),
            strings: String::new(),
        }),
    })
}

/// The stage as it is where the lists are in columns.
#[verus_spec(r =>
    requires
        exists|columns: Seq<(Seq<char>, Type)>| #[trigger] meant_computed(columns, *of),
    ensures
        reads_hidden(*of, r),
)]
fn over_columns(of: &Expand) -> Expand {
    proof_decl! { let ghost columns = choose|columns: Seq<(Seq<char>, Type)>| #[trigger] meant_computed(columns, *of); }
    let mut lists: Vec<(Item, Option<Type>)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.lists@.len(),
            lists@.len() == i,
            meant_computed(columns, *of),
            forall|k: int| 0 <= k < i ==> {
                let one = #[trigger] lists@[k];
                one.1 == of.lists@[k].1 && one.0.gives is Named && name_of(one.0) == name_of(of.lists@[k].0)
                    && list_of(one.0) == Some(hides_as(*of, k))
            },
        decreases of.lists@.len() - i,
    ))]
    while i < of.lists.len() {
        proof! { assert(is_computed(columns, of.lists@[i as int])); }
        let (one, to) = &of.lists[i];
        if let Some((name, _)) = named_value(one) {
            proof_decl! { let ghost before = lists@; }
            lists.push((column_as(one, name, &as_hidden(name)), *to));
            proof! {
                assert forall|k: int| 0 <= k < i implies #[trigger] lists@[k] == before[k] by {}
            }
        }
        i += 1;
    }
    let limit = match &of.limit {
        Some(n) => same_count(n),
        None => None,
    };
    #[expect(
        clippy::manual_map,
        reason = "Verus has no specification of `Option::map` with a closure of ours"
    )]
    let index = match &of.index {
        Some(index) => Some(index.clone()),
        None => None,
    };
    Expand {
        as_arrays: false,
        index,
        lists,
        limit,
        copied: false,
        later: Vec::new(),
        shown: same_names(&of.shown),
        asked: None,
    }
}

/// The column that each list is in with the name of its elements, and those columns.
#[verus_spec(r =>
    requires
        exists|columns: Seq<(Seq<char>, Type)>| #[trigger] meant_computed(columns, *of),
        reads_hidden(*of, *over),
    ensures
        are_pairs(r.0@, *over),
        r.1@.map_values(|n: String| n@) == all_hidden(*of),
)]
fn pairs_of(
    of: &Expand,
    #[expect(unused_variables, reason = "what the proof is said of")] over: &Expand,
) -> (Vec<(String, String)>, Vec<String>) {
    proof_decl! { let ghost columns = choose|columns: Seq<(Seq<char>, Type)>| #[trigger] meant_computed(columns, *of); }
    let mut pairs: Vec<(String, String)> = Vec::new();
    let mut gone: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.lists@.len(),
            pairs@.len() == i,
            gone@.len() == i,
            meant_computed(columns, *of),
            reads_hidden(*of, *over),
            forall|k: int| 0 <= k < i ==> makes(#[trigger] pairs@[k], over.lists@[k].0),
            forall|k: int| 0 <= k < i ==> (#[trigger] gone@[k])@ == hides_as(*of, k),
        decreases of.lists@.len() - i,
    ))]
    while i < of.lists.len() {
        proof! { assert(is_computed(columns, of.lists@[i as int])); }
        if let Some((name, _)) = named_value(&of.lists[i].0) {
            proof_decl! { let ghost (before, less) = (pairs@, gone@); }
            pairs.push((as_hidden(name), name.clone()));
            gone.push(as_hidden(name));
            proof! {
                lemma_as_list(name@, name@);
                assert(makes(pairs@[i as int], over.lists@[i as int].0));
                assert forall|k: int| 0 <= k < i implies #[trigger] pairs@[k] == before[k] by {}
                assert forall|k: int| 0 <= k < i implies #[trigger] gone@[k] == less[k] by {}
            }
        }
        i += 1;
    }
    proof! { assert(gone@.map_values(|n: String| n@) =~= all_hidden(*of)); }
    (pairs, gone)
}

#[verus_verify]
impl Kql<'_> {
    /// A row for each element of such lists. Each is set in a column of its own, the stage reads
    /// those, and they go again.
    #[verus_spec(r =>
        requires
            meant_computed(known(table.columns@), *of),
        ensures
            forall|s: Stage| (s.is matches Does::Expand(x) && x == *of) ==> #[trigger] walks_stage(*old(self), table, *final(self), r, s),
        decreases *of, 0nat,
    )]
    pub(super) fn computed(&mut self, table: Table, of: &Expand) -> Table {
        proof_decl! {
            let ghost was = table;
            let ghost columns = known(table.columns@);
        }
        let mut row = Row::of(&table);
        proof_decl! {
            let ghost row0 = row;
            let ghost mut made: Seq<(Term, Type)> = Seq::empty();
            let ghost values = computed_values(*of);
        }
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut i = 0;
        proof! { assert(walks_terms(*self, row0, *self, row, values.take(0), made)); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of.lists@.len(),
                values == computed_values(*of),
                meant_computed(columns, *of),
                sets_lists(set@, *of, made, i as nat),
                walks_terms(*old(self), row0, *self, row, values.take(i as int), made),
            decreases of.lists@.len() - i,
        ))]
        while i < of.lists.len() {
            proof! { assert(is_computed(columns, of.lists@[i as int])); }
            if let Some((name, value)) = named_value(&of.lists[i].0) {
                proof_decl! { let ghost (k1, row1, sofar, before) = (*self, row, made, set@); }
                let one = self.stored(value, &mut row, false);
                proof_decl! { let ghost both = one; }
                proof! {
                    assert(values[i as int] == *value);
                    lemma_one_more_term(*old(self), row0, k1, row1, *self, row, values, i as int, sofar, both);
                    made = sofar.push(both);
                }
                set.push((as_hidden(name), one.0));
                proof! {
                    assert forall|k: int| 0 <= k < i implies #[trigger] set@[k] == before[k] && made[k] == sofar[k] by {}
                }
            }
            i += 1;
        }
        proof! { assert(values.take(i as int) =~= values); }
        proof_decl! { let ghost (row1, sets) = (row, set@); }
        let over = over_columns(of);
        let (pairs, gone) = pairs_of(of, &over);
        let then = casts_of(self.s.followed(), &over, &pairs);
        let plan = table.plan.map(set);
        let table = Table { plan, ..table };
        // The number's name is found over the columns as the lists leave them.
        proof_decl! { let ghost listed = spread_columns(columns, over, of.lists@.len()); }
        proof! {
            lemma_spread_names(columns, over, pairs@);
            vstd::std_specs::vec::axiom_spec_len(&table.columns);
            vstd::std_specs::vec::axiom_spec_len(&pairs);
        }
        let number = {
            proof_with! { Ghost(listed) }
            number_name(&table.columns, &pairs, of.index.as_ref())
        };
        proof_decl! { let ghost (listing, first, names) = (table, table.plan.formal(), gone@); }
        let table = spread(table, &over, pairs, then, number.as_ref());
        proof_decl! { let ghost (spread_out, second) = (table, table.plan.formal()); }
        let plan = table.plan.without(gone);
        let r = Table { plan, ..table };
        proof! {
            lemma_resolved(listed, over, number);
            if was.copies.keeps_none() && was.order@.len() == 0 {
                assert(is_spread(listing, spread_out, resolved(listed, over), self.s.follows().says().rows));
                assert(is_listed(was, r, *of, resolved(listed, over), sets, names, first, second, self.s.follows().says().rows));
            }
            assert forall|s: Stage| (s.is matches Does::Expand(x) && x == *of) implies #[trigger] walks_stage(*old(self), was, *self, r, s) by {
                lemma_computed_placed(*old(self), was, row0, *self, row1, r, s, *of, over, sets, made, names, first, second, number);
            }
        }
        r
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use opentide_core::ByteSpan;

    use super::{are_computed_apart, as_hidden, whole_value};
    use crate::form::Plan;
    use crate::kql::tree::{Argument, Call, Expand, Expr, Gives, Item, Name, Reach, Says, Stands};
    use crate::kql::types::{Table, Type};

    fn expr(says: Says) -> Expr {
        let at = ByteSpan::new(0, 0);
        Expr {
            at,
            outer: at,
            says,
        }
    }

    fn name(text: &str) -> Expr {
        expr(Says::Name(Name {
            text: text.to_owned(),
            at: ByteSpan::new(0, 0),
            stands: Stands::Nothing,
        }))
    }

    fn call(function: &str, args: Vec<Expr>) -> Expr {
        expr(Says::Call(Call {
            at: ByteSpan::new(0, 0),
            name: function.to_owned(),
            stands: Stands::Nothing,
            args: args.into_iter().map(Argument::Of).collect(),
            reach: Reach::default(),
        }))
    }

    /// `mv-apply x = <value>`.
    fn of(value: Expr) -> Expand {
        let item = Item {
            at: ByteSpan::new(0, 0),
            gives: Gives::Named("x".to_owned(), Some(value)),
        };
        Expand {
            as_arrays: false,
            index: None,
            lists: vec![(item, None)],
            limit: None,
            copied: false,
            later: Vec::new(),
            shown: BTreeSet::new(),
            asked: None,
        }
    }

    fn table(columns: &[(&str, Type)], open: bool) -> Table {
        let columns: Vec<_> = columns
            .iter()
            .map(|&(name, ty)| (name.to_owned(), ty))
            .collect();
        let names = columns.iter().map(|(name, _)| name.clone()).collect();
        Table::new(Plan::reference("T", names), columns, open)
    }

    const COLUMNS: [(&str, Type); 2] = [("d", Type::Dyn), ("s", Type::Str)];

    fn member() -> Expr {
        expr(Says::Member(Box::new(name("d")), "a".to_owned()))
    }

    /// A member, an element, a `split` and a text column read as JSON stand for all of a list.
    #[test]
    fn a_value_that_stands_for_all_of_a_list_is_taken() {
        let element = expr(Says::Index(Box::new(name("d")), Box::new(name("s"))));
        let parsed = ["parse_json", "todynamic", "parsejson"];
        let mut values = vec![member(), element, call("split", vec![name("s"), name("s")])];
        values.extend(parsed.map(|one| call(one, vec![name("s")])));
        let table = table(&COLUMNS, false);
        for (i, value) in values.into_iter().enumerate() {
            assert!(whole_value(&table, &of(value)), "{i}");
        }
    }

    /// A column, a call that may give one back, and a parse of anything but a text column are
    /// not.
    #[test]
    fn a_value_that_may_be_a_column_is_not_taken() {
        let values = vec![
            name("d"),
            name("s"),
            call("iff", vec![name("s"), name("d"), name("d")]),
            call("parse_json", vec![call("tostring", vec![name("d")])]),
            call("parse_json", vec![name("d")]),
            call("parse_json", vec![name("s"), name("s")]),
        ];
        let table = table(&COLUMNS, false);
        for (i, value) in values.into_iter().enumerate() {
            assert!(!whole_value(&table, &of(value)), "{i}");
        }
    }

    /// Nor a list with a type, a number or a limit, one of two, or one of a table that is open
    /// or has the column that the list is set in.
    #[test]
    fn more_than_the_one_value_is_not_taken() {
        let closed = table(&COLUMNS, false);
        let mut typed = of(member());
        typed.lists[0].1 = Some(Type::Str);
        assert!(!whole_value(&closed, &typed));
        let mut numbered = of(member());
        numbered.index = Some("i".to_owned());
        assert!(!whole_value(&closed, &numbered));
        let mut limited = of(member());
        limited.limit = Some(name("s"));
        assert!(!whole_value(&closed, &limited));
        let mut two = of(member());
        two.lists.extend(of(member()).lists);
        assert!(!whole_value(&closed, &two));
        let taken = [COLUMNS[0], COLUMNS[1], ("list::x", Type::Long)];
        assert!(!whole_value(&table(&taken, false), &of(member())));
        assert!(!whole_value(&table(&COLUMNS, true), &of(member())));
    }

    /// A column called as the one that a list would be set in keeps the list out of it.
    #[test]
    fn a_column_of_the_tables_is_not_set_over() {
        assert!(are_computed_apart(&table(&COLUMNS, false), &of(member())));
        let taken = [COLUMNS[0], ("list::x", Type::Long)];
        assert!(!are_computed_apart(&table(&taken, false), &of(member())));
    }

    #[test]
    fn a_list_has_a_column_of_the_lowerings_own() {
        assert_eq!(as_hidden("part"), "list::part");
    }
}
