//! `summarize`: its groups, its aggregates and `arg_max`.
//!
//! Verus: pending #5243

use super::columns::{list_of, unnamed};
use super::union::apart;
use super::{Item, field_of, reads};
use crate::form::{Aggregate, Frame, From, Keys, Limit, Order, Term, under};
use crate::kql::aggregate::{Found, Given, column_of, order_by};
use crate::kql::as_list::keeps_its_lists;
use crate::kql::convert::{as_text, is_exact};
use crate::kql::scalar::Row;
use crate::kql::tree::{Argument, Call, Gives};
use crate::kql::types::{Columns, Table, Type};
use crate::kql::{Kql, tree};
use crate::words::{BoxRows, MissingKey, OnEmpty};
use opentide_core::ByteSpan;
use opentide_mir::{Json, Kind as Is};
use std::collections::BTreeSet;

fn agg_name(of: &Aggregate) -> Option<String> {
    under(of.draft(), "name")
        .and_then(as_text)
        .map(str::to_owned)
}

/// Whether an aggregate gives the values it reads, as a list.
fn collects(of: &Aggregate) -> bool {
    let what = under(of.draft(), "agg").and_then(as_text);
    matches!(what, Some("list" | "set"))
}

/// Whether an aggregate reads no column that can hold a list.
fn strings_alone(of: &Aggregate, table: &Table) -> bool {
    under(of.draft(), "of").is_some_and(|read| !reads_loose(read, table))
}

fn reads_loose(of: &Json, table: &Table) -> bool {
    if let Some(name) = under(of, "field").and_then(as_text) {
        return table.find(name).is_none_or(Type::is_loose);
    }
    match &of.kind {
        Is::List(items) => items.iter().any(|one| reads_loose(one, table)),
        Is::Object(members) => members.iter().any(|(_, one)| reads_loose(one, table)),
        _ => false,
    }
}

pub(super) fn named_as(of: &Aggregate, name: &str) -> bool {
    under(of.draft(), "name").and_then(as_text) == Some(name)
}

/// The call of an item that has a `*`, with the names it is under.
fn star_call(of: &tree::Item) -> Option<(&Call, Vec<&str>)> {
    of.call()
        .filter(|(call, _)| call.args.iter().any(Argument::is_star))
}

/// Whether Kusto refuses these names for the columns of an aggregate: one is there twice, or is
/// a key's.
fn clash(names: &[&str], keys: &[Item]) -> bool {
    (names.iter().enumerate())
        .any(|(n, name)| names[..n].contains(name) || keys.iter().any(|key| key.name == *name))
}

/// A `summarize` that picks a row with `*`: the aggregate that picks it, the names it is under,
/// and the aggregates before and after it.
struct Picking<'q> {
    call: &'q Call,
    names: Vec<&'q str>,
    before: &'q [tree::Item],
    after: &'q [tree::Item],
}

impl Picking<'_> {
    /// The columns of the row under these names. A name goes to a place, which has to be known.
    fn named(&self, mut given: Vec<Given>) -> Option<Vec<Given>> {
        let placed = given.iter().take_while(|one| one.is_placed).count();
        if self.names.len() > placed {
            return None;
        }
        for (one, name) in given.iter_mut().zip(&self.names) {
            (*name).clone_into(&mut one.name);
        }
        Some(given)
    }
}

impl Kql<'_> {
    /// `summarize`.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    pub(super) fn summarized(
        &mut self,
        table: Table,
        aggs: &[tree::Item],
        by: &[tree::Item],
        at: ByteSpan,
    ) -> Table {
        let keyed = !by.is_empty();
        // The columns without a name are counted on from the keys.
        let mut count = 0_usize;
        let mut row = Row::of(&table);
        let keys = self.items_from(by, &mut row, &mut count);
        // The keys that are columns, under any name: `*` leaves them out.
        let grouped: Vec<String> = (by.iter().zip(&keys))
            .filter_map(|(of, key)| match &of.gives {
                Gives::Unnamed(of) | Gives::Named(_, Some(of)) => {
                    column_of(of, (&key.term, key.ty), &row).map(str::to_owned)
                }
                _ => None,
            })
            .collect();
        // `arg_max(t, *) by k` is the row itself; the other aggregates stand beside
        // every row of the group before that one is picked.
        let star = aggs.iter().position(|item| {
            star_call(item).is_some_and(|(call, _)| {
                matches!(call.name.as_str(), "arg_max" | "arg_min" | "take_any")
            })
        });
        let stars = aggs.iter().filter(|item| star_call(item).is_some()).count();
        if let Some(n) = star
            && keyed
            && (stars == 1 || table.open)
            && let Some((call, names)) = star_call(&aggs[n])
        {
            if stars > 1 || clash(&names, &keys) {
                return self.unlowered("summarize", at, table, BoxRows::Any);
            }
            let (before, after) = (&aggs[..n], &aggs[n + 1..]);
            let of = Picking {
                call,
                names,
                before,
                after,
            };
            return self.picked(table, &of, keys, &grouped, count, at);
        }
        let mut row = Row::of(&table);
        row.aggregates = Some(Found {
            aggregates: Vec::new(),
            keyed,
            order: table.order.clone(),
        });
        let mut items: Vec<(String, Term, Type)> = Vec::new();
        for item in aggs {
            if star_call(item).is_some() && row.open {
                return self.unlowered("summarize", at, table, BoxRows::Any);
            }
            items.extend(self.aggregate(item, &grouped, &mut row, &mut count));
        }
        let mut found = row
            .aggregates
            .take()
            .map(|f| f.aggregates)
            .unwrap_or_default();
        let names: Vec<String> = (keys.iter().map(|key| key.name.clone()))
            .chain(items.iter().map(|(name, ..)| name.clone()))
            .collect();
        let mut names = apart(&names).into_iter();
        let mut columns: Columns = Vec::new();
        let mut by: Vec<(String, Term)> = Vec::new();
        for (key, name) in keys.into_iter().zip(&mut names) {
            columns.push((name.clone(), key.ty));
            by.push((name, key.term));
        }
        let mut set = Vec::new();
        let mut direct = Vec::new();
        for ((_, term, ty), name) in items.into_iter().zip(names) {
            columns.push((name.clone(), ty));
            // A value that is one aggregate has its column's name from the start.
            let hidden = under(term.draft(), "field").and_then(as_text);
            match hidden.and_then(|h| found.iter().position(|a| named_as(a, h))) {
                Some(n) => {
                    let agg = found.remove(n);
                    direct.push(agg.with("name", name.as_str()));
                }
                None => set.push((name, term)),
            }
        }
        // What collects values gives a list, of one value too.
        // Its elements are the values that it was given, each read as one.
        let lists: Vec<(String, bool)> = (direct.iter())
            .filter(|agg| collects(agg))
            .filter_map(|agg| Some((agg_name(agg)?.clone(), strings_alone(agg, &table))))
            .chain(
                (set.iter())
                    .filter(|(_, term)| is_exact(term.draft()))
                    .map(|(name, term)| (name.clone(), keeps_its_lists(term.draft()))),
            )
            .collect();
        let gone: Vec<String> = found.iter().filter_map(agg_name).collect();
        direct.extend(found);
        let plan = table
            .plan
            .group(Keys::by(by, MissingKey::Same), direct, OnEmpty::Row);
        let plan = if set.is_empty() && gone.is_empty() {
            plan
        } else {
            let plan = plan.map(set);
            if gone.is_empty() {
                plan
            } else {
                plan.with("drop", list_of(&gone))
            }
        };
        let mut table = Table::new(plan, columns, false);
        for (name, within) in lists {
            if within {
                table.copies.says(&name, true);
            } else {
                table.copies.says_top(&name);
            }
        }
        table
    }

    /// The columns of one aggregate, before they are numbered apart. The `grouped` are the
    /// columns that are keys.
    fn aggregate(
        &mut self,
        item: &tree::Item,
        grouped: &[String],
        row: &mut Row<'_>,
        count: &mut usize,
    ) -> Vec<(String, Term, Type)> {
        let made = item.call().and_then(|(call, names)| {
            let several = matches!(
                call.name.as_str(),
                "arg_max" | "arg_min" | "argmax" | "argmin" | "percentiles" | "take_any" | "any"
            );
            if !several {
                return None;
            }
            let mut made = self.several(call, grouped, row)?;
            if names.len() > made.len() {
                return None;
            }
            for (made, name) in made.iter_mut().zip(names) {
                name.clone_into(&mut made.0);
            }
            Some(made)
        });
        if let Some(made) = made {
            return made;
        }
        let one = match &item.gives {
            Gives::Named(name, value) => self.assignment(name, value.as_ref(), row),
            Gives::Unnamed(of) => {
                let name = (self.title(of, row)).unwrap_or_else(|| unnamed(row, count));
                let (term, ty) = self.term(of, row);
                return vec![(name, term, ty)];
            }
            Gives::Several(..) => self.whole_item(item.at, "Column1"),
        };
        vec![(one.name, one.term, one.ty)]
    }

    /// `summarize arg_max(t, *), … by …`: one row of each group, as it is.
    fn picked(
        &mut self,
        table: Table,
        of: &Picking<'_>,
        keys: Vec<Item>,
        grouped: &[String],
        mut count: usize,
        at: ByteSpan,
    ) -> Table {
        let mut row = Row::of(&table);
        let given = self.row_picked(of.call, grouped, &mut row);
        let Some(given) = given.and_then(|given| of.named(given)) else {
            return self.unlowered("summarize", at, table, BoxRows::Any);
        };
        let order = match of.call.name.as_str() {
            "take_any" => Order::default(),
            which => order_by(which, &given[0]),
        };
        // The aggregates beside it, each over its whole group.
        row.aggregates = Some(Found {
            aggregates: Vec::new(),
            keyed: true,
            order: table.order.clone(),
        });
        let mut before = Vec::new();
        for item in of.before {
            before.extend(self.aggregate(item, grouped, &mut row, &mut count));
        }
        let mut after = Vec::new();
        for item in of.after {
            after.extend(self.aggregate(item, grouped, &mut row, &mut count));
        }
        let found = row
            .aggregates
            .take()
            .map(|f| f.aggregates)
            .unwrap_or_default();
        // What collects values gives a list, of one value too.
        let lists: Vec<String> = (found.iter().filter(|agg| collects(agg)))
            .filter_map(agg_name)
            .collect();
        let mut table = Self::let_go(table, true);
        // A key that is not a column of its own becomes one.
        let mut set = Vec::new();
        let mut per = Vec::new();
        for (n, key) in keys.iter().enumerate() {
            if field_of(&key.term).is_some() {
                per.push(key.term.again());
                continue;
            }
            let hidden = format!("key::{}", n + 1);
            set.push((hidden.clone(), key.term.again()));
            per.push(Term::field(&hidden, None));
        }
        // What goes, where no column is given its name: what the row had for a while, and each
        // column that is given under another name or not at all.
        let mut gone: Vec<String> = (table.order.drain(..).map(|(name, ..)| name))
            .chain(found.iter().filter_map(agg_name))
            .chain(set.iter().map(|(name, _)| name.clone()))
            .chain(table.columns.iter().map(|(name, _)| name.clone()))
            .chain(grouped.iter().cloned())
            .chain(given.iter().filter_map(|one| one.column.clone()))
            .collect();
        let made: Vec<(String, Term, Type)> = (keys.iter().zip(&per))
            .map(|(key, term)| (key.name.clone(), term.again(), key.ty))
            .chain(before)
            .chain(given.into_iter().map(|one| (one.name, one.term, one.ty)))
            .chain(after)
            .collect();
        let names: Vec<String> = made.iter().map(|(name, ..)| name.clone()).collect();
        let names = apart(&names);
        let mut seen = BTreeSet::new();
        gone.retain(|name| !names.contains(name) && seen.insert(name.clone()));
        table = table.with(|plan| {
            let plan = if set.is_empty() { plan } else { plan.map(set) };
            let same =
                |of: &[Term]| Keys::by(of.iter().map(Term::again).collect(), MissingKey::Same);
            let plan = if found.is_empty() {
                plan
            } else {
                plan.window(same(&per), Order::default(), Frame::All, found)
            };
            plan.keep(Limit::by(From::Engine, 1), same(&per), order)
        });
        let mut columns: Columns = Vec::new();
        let mut set = Vec::new();
        for ((_, mut term, ty), name) in made.into_iter().zip(names) {
            columns.push((name.clone(), ty));
            let list = field_of(&term).filter(|of| lists.iter().any(|list| list == of));
            if let Some(list) = list {
                // Read as a value, a list of one would be its element from here on.
                term = Term::held(list, None);
            }
            // Set to itself, a column would lose a list of one.
            if !reads(&term, &name) {
                set.push((name, term));
            }
        }
        let copies = table.copies.made(&set);
        let held = table.copies.these_go(copies, &gone);
        gone.retain(|name| !held.contains(name));
        table.columns = columns;
        table.with(|plan| match (set.is_empty(), gone.is_empty()) {
            (true, true) => plan,
            (true, false) => plan.without(gone),
            (false, true) => plan.map(set),
            (false, false) => plan.map(set).with("drop", list_of(&gone)),
        })
    }
}
