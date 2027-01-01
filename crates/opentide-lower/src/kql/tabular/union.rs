//! `union`: its legs, and the columns that have several types among them.
//!
//! A `union` whose tables give no name two types, without `kind=inner`, is proved to give the
//! rows of each ([`crate::kql::united`]), with the names of `withsource`. The rest is not yet.
//!
//! Verus: pending #5243

use std::collections::BTreeSet;

use vstd::prelude::*;

use super::beside::with_number;
use super::columns::list_of;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::kql::frame::known;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::joined::{clashes, leg_name, leg_names};
#[cfg(verus_keep_ghost)]
use crate::kql::tagged::{all_tagged, is_map, is_tagged, lemma_tag_free, names_legs, tags_of};
use crate::kql::tree::{Leg, Union};
#[cfg(verus_keep_ghost)]
use crate::kql::tree::{Primary, Stands};
use crate::kql::types::{Columns, Table, Type};
#[cfg(verus_keep_ghost)]
use crate::kql::united::{
    all_bare, columns_seen, gathers, is_one_more, is_split, is_together, lemma_gathers_none,
    lemma_gathers_one, lemma_merges_clash, lemma_merges_new, lemma_merges_next, lemma_merges_none,
    lemma_merges_same, lemma_no_union, lemma_union_past, lemma_union_split, lemma_united, merges,
    plans_of, puts_texts, walks_union,
};
use crate::kql::{Kql, MOST_WORK, looked_up};
#[cfg(verus_keep_ghost)]
use crate::made::{each, nodes::is_node};
use crate::words::BoxRows;
use opentide_core::ByteSpan;

/// A name nobody has yet: itself, or with the first number that makes it one.
pub(super) fn fresh(name: &str, taken: impl Fn(&str) -> bool) -> String {
    if !taken(name) {
        return name.to_owned();
    }
    let mut n = 1_usize;
    loop {
        let one = format!("{name}{n}");
        if !taken(&one) {
            return one;
        }
        n += 1;
    }
}

/// A column of a `union` that has one name and several types in its legs, for
/// one of those types.
pub(super) struct Split {
    of: String,
    ty: Type,
    /// Its name after the `union`.
    now: String,
}

/// Those columns. A name that a leg has already, one of `before`, gets a number.
fn by_type(all: &[(String, Vec<Type>)], before: &[String]) -> Vec<Split> {
    let taken = |name: &str| before.iter().any(|n| n == name);
    all.iter()
        .filter(|(_, types)| types.len() > 1)
        .flat_map(|(of, types)| types.iter().map(move |ty| (of, *ty)))
        .map(|(of, ty)| Split {
            of: of.clone(),
            ty,
            now: fresh(&format!("{of}_{}", ty.name()), taken),
        })
        .collect()
}

/// What a leg of a `union` sets, and what it then drops, for its columns to have
/// the names they have after it. `all` are the columns the `union` keeps.
fn renamed_by_type(
    leg: &Table,
    all: &[(String, Vec<Type>)],
    split: &[Split],
) -> (Vec<(String, Term)>, Vec<String>) {
    let mut set = Vec::new();
    let mut gone = Vec::new();
    for (now, ty) in &leg.columns {
        let was = leg.before(now);
        if !all.iter().any(|(name, _)| name == was) {
            // `kind=inner` leaves it out.
            continue;
        }
        let mut named = split.iter().filter(|one| one.of == was).peekable();
        let to = if named.peek().is_none() {
            was
        } else if let Some(one) = named.find(|one| one.ty == *ty) {
            one.now.as_str()
        } else {
            // Of a type nobody knows, it is neither. Under its old name, a later
            // stage would take it for a column of that name.
            gone.push(now.clone());
            continue;
        };
        if to != now {
            set.push((to.to_owned(), Term::field(now, None)));
            gone.push(now.clone());
        }
    }
    (set, gone)
}

/// Where some columns have this name.
#[verus_spec(r =>
    ensures
        match r {
            Some(k) => k < columns@.len() && known(columns@)[k as int] == (name@, columns@[k as int].1),
            None => forall|k: int|
                0 <= k < columns@.len() ==> (#[trigger] known(columns@)[k]).0 != name@,
        },
)]
fn place_of(columns: &[(String, Type)], name: &str) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] known(columns@)[k]).0 != name@,
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        if columns[i].0.as_str() == name {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Puts the columns of one more table of a `union` beside those of the tables before it.
/// Not where a name has two types then.
#[verus_spec(r =>
    requires
        i < of@.len(),
        merges(columns_seen(of@), i as nat, 0, known(old(all)@)),
    ensures
        r ==> merges(columns_seen(of@), (i + 1) as nat, 0, known(final(all)@)),
        !r ==> exists|name: Seq<char>| #[trigger] clashes(columns_seen(of@), name),
)]
fn puts_beside(all: &mut Columns, of: &[Table], i: usize) -> bool {
    let columns = &of[i].columns;
    let mut m = 0;
    proof! { assert(columns_seen(of@)[i as int] == known(columns@)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i < of@.len(),
            m <= columns@.len(),
            columns_seen(of@)[i as int] == known(columns@),
            merges(columns_seen(of@), i as nat, m as nat, known(all@)),
        decreases columns@.len() - m,
    ))]
    while m < columns.len() {
        let (name, ty) = (&columns[m].0, columns[m].1);
        proof! { assert(known(columns@)[m as int] == (name@, ty)); }
        match place_of(all, name) {
            Some(k) => {
                if !all[k].1.is(ty) {
                    proof! {
                        lemma_merges_clash(columns_seen(of@), i as nat, m as nat, known(all@), k as int);
                    }
                    return false;
                }
                proof! {
                    lemma_merges_same(columns_seen(of@), i as nat, m as nat, known(all@), k as int);
                }
            }
            None => {
                proof! {
                    lemma_merges_new(columns_seen(of@), i as nat, m as nat, known(all@), (name@, ty));
                }
                proof_decl! { let ghost was = all@; }
                all.push((name.clone(), ty));
                proof! { assert(known(all@) =~= known(was).push((name@, ty))); }
            }
        }
        m += 1;
    }
    proof! { lemma_merges_next(columns_seen(of@), i as nat, known(all@)); }
    true
}

#[verus_verify]
impl Kql<'_> {
    /// `union`: the rows of every leg. Columns of one name and two types become
    /// two, `a_long` and `a_string`, or `a_long1` where a leg has an `a_long`.
    #[verus_spec(r =>
        ensures
            walks_union(*old(self), input, *final(self), r, *of),
        decreases *of, 2nat,
    )]
    pub(super) fn union(&mut self, of: &Union, input: Option<Table>, at: ByteSpan) -> Table {
        proof_decl! { let ghost given = input; }
        if names_nothing(of) {
            let r = self.nameless(input, at);
            proof! { lemma_no_union(*old(self), given, *self, r, *of); }
            return r;
        }
        let first = input.is_some();
        let mut tables: Vec<Table> = Vec::new();
        if let Some(input) = input {
            tables.push(input);
        }
        proof! {
            assert(tables@ =~= match given {
                Some(t) => seq![t],
                None => Seq::empty(),
            });
            lemma_gathers_none(*self, given, tables@, of.legs@);
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of.legs@.len(),
                given == input,
                first == (given is Some),
                tables@.len() == i + if first { 1int } else { 0 },
                gathers(*old(self), given, *self, tables@, of.legs@, i as nat),
            decreases of.legs@.len() - i,
        ))]
        while i < of.legs.len() {
            if self.is_too_much() {
                let r = Self::nowhere(Plan::values(Vec::new(), Vec::new()));
                proof! { lemma_union_past(*old(self), given, *self, tables@, *self, r, *of, i as nat); }
                return r;
            }
            proof_decl! { let ghost was = *self; }
            // What was too large for a module stays so, whatever a leg does.
            let large = self.s.take_large();
            proof_decl! { let ghost clean = *self; }
            let table = self.primary(&of.legs[i].of);
            proof_decl! { let ghost done = *self; }
            self.s.again_large(large);
            proof! {
                lemma_gathers_one(
                    *old(self), given, was, tables@, clean, done, table, *self, of.legs@, i as nat,
                );
            }
            tables.push(table);
            i += 1;
        }
        proof_decl! { let ghost (mid, all) = (*self, tables@); }
        if of.inner {
            let r = self.mixed_union(of, tables, first);
            proof! { lemma_no_union(*old(self), given, *self, r, *of); }
            return r;
        }
        let Some(columns) = self.beside(&tables, of) else {
            let r = self.mixed_union(of, tables, first);
            proof! { lemma_union_split(*old(self), given, mid, all, *self, r, *of); }
            return r;
        };
        if self.is_too_much() {
            let r = Self::nowhere(Plan::values(Vec::new(), Vec::new()));
            proof! {
                lemma_union_past(*old(self), given, mid, all, *self, r, *of, of.legs@.len());
            }
            return r;
        }
        proof_decl! { let ghost apart = known(columns@); }
        let (tables, columns) = match &of.tag {
            Some(tag) => named_by_table(of, tag, tables, columns, first),
            None => (tables, columns),
        };
        proof_decl! { let ghost put = tables@; }
        let r = self.together(tables, columns);
        proof! { lemma_united(*old(self), given, mid, all, put, apart, *self, r, *of); }
        r
    }

    /// The columns of some tables beside each other, each name once. None where a name has two
    /// types, a table has names of before a `union`, or the column of `withsource` is not one
    /// more.
    #[verus_spec(r =>
        ensures
            *final(self) == (Kql { work: final(self).work, ..*old(self) }),
            final(self).work >= old(self).work,
            match r {
                Some(columns) => final(self).work < MOST_WORK ==> merges(
                    columns_seen(tables@),
                    tables@.len(),
                    0,
                    known(columns@),
                ) && is_one_more(tables@, of.tag),
                None => is_split(tables@, of.tag),
            },
    )]
    fn beside(&mut self, tables: &[Table], of: &Union) -> Option<Columns> {
        let before = self.work;
        let mut all: Columns = Vec::new();
        proof! {
            assert(known(all@) =~= Seq::empty());
            lemma_merges_none(columns_seen(tables@));
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= tables@.len(),
                before == old(self).work,
                *self == (Kql { work: self.work, ..*old(self) }),
                self.work >= old(self).work,
                merges(columns_seen(tables@), i as nat, 0, known(all@)),
            decreases tables@.len() - i,
        ))]
        while i < tables.len() {
            self.takes_looked_up(tables[i].columns.len(), all.len());
            if self.is_too_much() {
                return Some(all);
            }
            // Both ways count from here again.
            if !tables[i].split.is_empty() || !puts_beside(&mut all, tables, i) {
                self.work = before;
                return None;
            }
            i += 1;
        }
        let apart = match &of.tag {
            Some(tag) => {
                proof! { lemma_tag_free(columns_seen(tables@), known(all@), tag@); }
                tables.len() > 1 && place_of(&all, tag).is_none()
            }
            None => true,
        };
        if !apart {
            self.work = before;
            return None;
        }
        Some(all)
    }

    /// The rows of some tables that give no name two types, with these columns.
    #[verus_spec(r =>
        ensures
            known(r.columns@) == known(columns@),
            is_together(self.names, tables@, r),
    )]
    fn together(&self, tables: Vec<Table>, columns: Columns) -> Table {
        proof_decl! { let ghost of = tables@; }
        let mut plans: Vec<Plan> = Vec::with_capacity(tables.len());
        let mut open = false;
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == of,
                plans@.len() == iter.index(),
                open == exists|i: int| 0 <= i < iter.index() && (#[trigger] of[i]).open,
                forall|i: int|
                    0 <= i < plans@.len() && (#[trigger] of[i]).copies.keeps_none()
                        && of[i].order@.len() == 0 ==> plans@[i] == of[i].plan,
        ))]
        for table in tables {
            open = open || table.open;
            plans.push(Self::unordered(table).plan);
        }
        proof! {
            if all_bare(of) {
                assert(plans@ =~= plans_of(of));
            }
        }
        let alone = plans.len() == 1;
        match plans.pop() {
            Some(plan) if alone => return Table::new(plan, columns, open),
            Some(last) => plans.push(last),
            None => {}
        }
        proof! {
            if all_bare(of) {
                assert(plans@ =~= plans_of(of));
            }
        }
        let plan = Plan::union(plans);
        proof_decl! { let ghost j = plan.formal(); }
        let r = self.never_missing(Table::new(plan, columns, open));
        proof! {
            assert(puts_texts(self.names, j, known(r.columns@), r.plan.formal()));
            if all_bare(of) {
                assert(is_node(j, "union"@, seq![("inputs"@, each(plans_of(of)))]));
            }
        }
        r
    }

    /// The rows of the tables of a `union` whose columns are not all what they were.
    #[verus_spec(
        ensures
            final(self).s == old(self).s,
            final(self).given == old(self).given,
            final(self).work >= old(self).work,
    )]
    fn mixed_union(&mut self, of: &Union, tables: Vec<Table>, first: bool) -> Table {
        let alone = tables.len() == 1;
        let (r, parts) = mixed(of, tables, first, self.work, &mut self.names);
        self.takes(parts);
        if alone { r } else { self.never_missing(r) }
    }

    /// One whose `withsource` has no name.
    // unproved(pending #5243): a stage that is not lowered
    #[verus_verify(external_body)]
    fn nameless(&mut self, input: Option<Table>, at: ByteSpan) -> Table {
        // The column has no name, so no module says it.
        match input {
            Some(input) => self.unlowered("union", at, input, BoxRows::Any),
            None => self.no_table("union", at),
        }
    }
}

/// Whether `withsource` names a column "".
#[verus_spec(r =>
    ensures
        r ==> (of.tag matches Some(tag) && tag@.len() == 0),
)]
fn names_nothing(of: &Union) -> bool {
    proof! { reveal_strlit(""); }
    match &of.tag {
        Some(tag) => tag.as_str() == "",
        None => false,
    }
}

/// The tables of a `union`, the first of them the one before it where `first`, each row with
/// the name of its table in one column more. That column is the first.
#[verus_spec(r =>
    requires
        of.tag matches Some(named) && named@ == tag@,
        tables@.len() == of.legs@.len() + if first { 1int } else { 0 },
    ensures
        known(r.1@) == seq![(tag@, Type::Str)] + known(columns@),
        names_legs(of.legs@) ==> all_tagged(tables@, r.0@, tags_of(first, *of)),
)]
fn named_by_table(
    of: &Union,
    tag: &str,
    tables: Vec<Table>,
    mut columns: Columns,
    first: bool,
) -> (Vec<Table>, Columns) {
    proof_decl! {
        let ghost (from, was) = (tables@, columns@);
        let ghost names = leg_names(*of, if first { Some("union_arg0"@) } else { None });
    }
    let mut named: Vec<Table> = Vec::with_capacity(tables.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == from,
            from.len() == of.legs@.len() + if first { 1int } else { 0 },
            names == leg_names(*of, if first { Some("union_arg0"@) } else { None }),
            named@.len() == iter.index(),
            names_legs(of.legs@) ==> forall|i: int|
                0 <= i < named@.len() ==> is_tagged(from[i], #[trigger] named@[i], tag@, names[i]),
    ))]
    for table in tables {
        let name = called(&of.legs, named.len(), first);
        proof_decl! { let ghost one = table; }
        let table = Kql::unordered(table);
        proof_decl! { let ghost input = table.plan.formal(); }
        let set = vec![(tag.to_owned(), Term::text(&name))];
        proof_decl! { let ghost pairs = set@; }
        let plan = table.plan.map(set);
        proof! {
            assert(is_map(plan.formal(), input, pairs));
        }
        let table = Table { plan, ..table };
        proof! {
            let i = named@.len() as int;
            assert(from[i] == one);
            if names_legs(of.legs@) {
                assert(is_tagged(one, table, tag@, names[i]));
            }
        }
        named.push(table);
    }
    columns.insert(0, (tag.to_owned(), Type::Str));
    proof! {
        assert(known(columns@) =~= seq![(tag@, Type::Str)] + known(was));
    }
    (named, columns)
}

/// What the column of `withsource` says of a table of the `union`: its name, or its number.
#[verus_spec(r =>
    requires
        i < legs@.len() + if first { 1int } else { 0 },
    ensures
        first && i == 0 ==> r@ == "union_arg0"@,
        !(first && i == 0) ==> ({
            let k = if first { i - 1 } else { i as int };
            (legs@[k].called is None ==> !(legs@[k].of.is matches Primary::Named(n) && n.stands is Nothing))
                ==> r@ == leg_name(legs@[k], i as nat)
        }),
)]
fn called(legs: &[Leg], i: usize, first: bool) -> String {
    if first && i == 0 {
        return "union_arg0".to_owned();
    }
    let leg = if first { &legs[i - 1] } else { &legs[i] };
    match &leg.called {
        Some(name) => name.clone(),
        None => with_number("union_arg", i as u128),
    }
}

/// The rows of the tables, the first of them the one before the `union` where `first`, with
/// how much was looked up. A name of two types is two columns, whose names the query then
/// writes where it wrote that one; `kind=inner` keeps the columns that every table has;
/// `withsource` names the table of each row.
// unproved(pending #5243): names of two types and `kind=inner`
#[verus_verify(external_body)]
fn mixed(
    of: &Union,
    tables: Vec<Table>,
    first: bool,
    work: usize,
    names: &mut BTreeSet<String>,
) -> (Table, usize) {
    let numbered = |i: usize| format!("union_arg{i}");
    let called: Vec<String> = (0..tables.len())
        .map(|i| {
            let leg = if first { i.checked_sub(1) } else { Some(i) };
            leg.and_then(|leg| of.legs.get(leg)?.called.clone())
                .unwrap_or_else(|| numbered(i))
        })
        .collect();
    let inner = of.inner;
    let open = tables.iter().any(|t| t.open);
    let mut parts = 0_usize;
    let mut all: Vec<(String, Vec<Type>)> = Vec::new();
    for leg in &tables {
        parts = parts.saturating_add(looked_up(leg.columns.len(), all.len()));
        if work.saturating_add(parts) >= MOST_WORK {
            let nothing = Plan::values(Vec::new(), Vec::new());
            return (Table::new(nothing, Vec::new(), true), parts);
        }
        for (name, ty) in leg.named_before() {
            match all.iter_mut().find(|(n, _)| n == name) {
                Some((_, types)) if types.contains(&ty) || ty == Type::Unknown => {}
                Some((_, types)) if *types == [Type::Unknown] => *types = vec![ty],
                Some((_, types)) => types.push(ty),
                None => all.push((name.to_owned(), vec![ty])),
            }
        }
    }
    let before: Vec<String> = all.iter().map(|(name, _)| name.clone()).collect();
    if inner && !open {
        all.retain(|(name, types)| {
            let has = |t: &Table| t.named_before().any(|(n, _)| n == name);
            types.len() == 1 && tables.iter().all(has)
        });
    }
    let split = by_type(&all, &before);
    for one in &split {
        // Who names `a` names the two that it becomes.
        if names.contains(&one.of) {
            names.insert(one.now.clone());
        }
    }
    let mut plans = Vec::new();
    for (name, leg) in called.iter().zip(tables) {
        let leg = Kql::unordered(leg);
        let (mut set, gone) = renamed_by_type(&leg, &all, &split);
        if let Some(tag) = &of.tag {
            set.push((tag.clone(), Term::text(name)));
        }
        plans.push(if set.is_empty() && gone.is_empty() {
            leg.plan
        } else {
            let plan = leg.plan.map(set);
            if gone.is_empty() {
                plan
            } else {
                plan.with("drop", list_of(&gone))
            }
        });
    }
    let mut columns: Columns = Vec::new();
    if let Some(tag) = &of.tag {
        columns.push((tag.clone(), Type::Str));
    }
    for (name, types) in all {
        match types.as_slice() {
            [one] => columns.push((name, *one)),
            _ => {
                let of = split.iter().filter(|one| one.of == name);
                columns.extend(of.map(|one| (one.now.clone(), one.ty)));
            }
        }
    }
    let alone = plans.len() == 1;
    let plan = match plans.pop() {
        Some(one) if alone => one,
        Some(last) => {
            plans.push(last);
            Plan::union(plans)
        }
        None => Plan::values(Vec::new(), Vec::new()),
    };
    let plan = if inner && !open {
        plan.project(Vec::new(), columns.iter().map(|(n, _)| n.clone()).collect())
    } else {
        plan
    };
    let mut table = Table::new(plan, columns, open);
    table.split = split.into_iter().map(|one| (one.now, one.of)).collect();
    (table, parts)
}

#[cfg(test)]
mod tests {
    use super::{Union, names_nothing};
    use crate::kql::looked_up;

    #[test]
    fn a_tag_with_no_name_names_nothing() {
        let of = |tag: Option<&str>| Union {
            inner: false,
            tag: tag.map(str::to_owned),
            legs: Vec::new(),
        };
        assert!(names_nothing(&of(Some(""))));
        assert!(!names_nothing(&of(Some("t"))));
        assert!(!names_nothing(&of(None)));
    }

    #[test]
    fn columns_are_looked_for_among_those_before_them() {
        assert_eq!(looked_up(0, 5), 0);
        assert_eq!(looked_up(3, 0), 3);
        assert_eq!(looked_up(2, 128), 4);
    }
}
