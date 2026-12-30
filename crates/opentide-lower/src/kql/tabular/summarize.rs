//! `summarize`: its groups, its aggregates and `arg_max`.
//!
//! Verus: pending #5243

use super::columns::{list_of, unnamed};
use super::union::fresh;
use super::{Item, reads};
use crate::form::{Aggregate, Frame, From, Keys, Limit, Order, Term, under};
use crate::kql::aggregate::Found;
use crate::kql::convert::{as_text, is_exact};
use crate::kql::scalar::Row;
use crate::kql::tree::{Argument, Call, Gives};
use crate::kql::types::{Columns, Table, Type};
use crate::kql::{Kql, tree};
use crate::words::{BoxRows, Dir, MissingKey, OnEmpty, Place};
use opentide_core::ByteSpan;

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

pub(super) fn named_as(of: &Aggregate, name: &str) -> bool {
    under(of.draft(), "name").and_then(as_text) == Some(name)
}

/// The call of an item that has a `*`, with the names it is under.
fn star_call(of: &tree::Item) -> Option<(&Call, Vec<&str>)> {
    of.call()
        .filter(|(call, _)| call.args.iter().any(Argument::is_star))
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
        keys: &[tree::Item],
        at: ByteSpan,
    ) -> Table {
        let keyed = !keys.is_empty();
        let mut keys = self.items(keys, &mut Row::of(&table));
        let mut columns: Columns = Vec::new();
        for key in &mut keys {
            key.name = fresh(&key.name, |n| columns.iter().any(|(c, _)| c == n));
            columns.push((key.name.clone(), key.ty));
        }
        // `arg_max(t, *) by k` is the row itself; the other aggregates stand beside
        // every row of the group before that one is picked.
        let star = aggs.iter().position(|item| {
            star_call(item).is_some_and(|(call, _)| {
                matches!(call.name.as_str(), "arg_max" | "arg_min" | "take_any")
            })
        });
        if let Some(n) = star
            && keyed
            && let Some((call, names)) = star_call(&aggs[n])
        {
            let others: Vec<&tree::Item> = (aggs.iter().enumerate())
                .filter(|(i, _)| *i != n)
                .map(|(_, item)| item)
                .collect();
            // A name of a key, given to the column compared too, is refused.
            let taken = names.iter().any(|n| keys.iter().any(|k| k.name == *n));
            if taken || names.len() > 1 || (call.name == "take_any" && !names.is_empty()) {
                return self.unlowered("summarize", at, table, BoxRows::Any);
            }
            let called = names.first().copied();
            return self.picked(table, (call, called), keys, &others, at);
        }
        let mut row = Row::of(&table);
        row.aggregates = Some(Found {
            aggregates: Vec::new(),
            keyed,
            order: table.order.clone(),
        });
        let mut items: Vec<(String, Term, Type)> = Vec::new();
        let mut count = 0_usize;
        for item in aggs {
            if star_call(item).is_some() && row.open {
                return self.unlowered("summarize", at, table, BoxRows::Any);
            }
            let made = item.call().and_then(|(call, names)| {
                let several = matches!(
                    call.name.as_str(),
                    "arg_max"
                        | "arg_min"
                        | "argmax"
                        | "argmin"
                        | "percentiles"
                        | "take_any"
                        | "any"
                );
                if !several {
                    return None;
                }
                let skip: Vec<String> = keys.iter().map(|k| k.name.clone()).collect();
                let mut made = self.several(call, &skip, &mut row)?;
                for (made, name) in made.iter_mut().zip(names) {
                    name.clone_into(&mut made.0);
                }
                Some(made)
            });
            if let Some(made) = made {
                items.extend(made);
                continue;
            }
            let one = match &item.gives {
                Gives::Named(name, value) => self.assignment(name, value.as_ref(), &mut row),
                Gives::Unnamed(of) => {
                    let name = self
                        .title(of, &row)
                        .unwrap_or_else(|| unnamed(&row, &mut count));
                    let (term, ty) = self.term(of, &mut row);
                    Item {
                        name,
                        term,
                        ty,
                        plain: false,
                    }
                }
                Gives::Several(..) => self.whole_item(item.at, "Column1"),
            };
            items.push((one.name, one.term, one.ty));
        }
        let mut found = row
            .aggregates
            .take()
            .map(|f| f.aggregates)
            .unwrap_or_default();
        let mut set = Vec::new();
        let mut direct = Vec::new();
        for (name, term, ty) in items {
            let name = fresh(&name, |n| columns.iter().any(|(c, _)| c == n));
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
        let lists = direct
            .iter()
            .filter(|agg| collects(agg))
            .filter_map(agg_name);
        let exact = set.iter().filter(|(_, term)| is_exact(term.draft()));
        let lists: Vec<String> = lists.chain(exact.map(|(name, _)| name.clone())).collect();
        let gone: Vec<String> = found.iter().filter_map(agg_name).collect();
        direct.extend(found);
        let by: Vec<(String, Term)> = keys.into_iter().map(|k| (k.name, k.term)).collect();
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
        for name in lists {
            table.copies.says(&name, true);
        }
        table
    }

    /// `summarize arg_max(t, *), … by …`: one row of each group, as it is.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    fn picked(
        &mut self,
        table: Table,
        (call, called): (&Call, Option<&str>),
        keys: Vec<Item>,
        others: &[&tree::Item],
        at: ByteSpan,
    ) -> Table {
        let name = call.name.as_str();
        let first = call.args.iter().find_map(|a| match a {
            Argument::Of(e) if name != "take_any" && !a.is_star() => Some(e),
            _ => None,
        });
        if others.iter().any(|o| star_call(o).is_some()) {
            return self.unlowered("summarize", at, table, BoxRows::Any);
        }
        let mut row = Row::of(&table);
        let by = first.map(|first| {
            let title = self.title(first, &row);
            let title = title.unwrap_or_else(|| format!("{}_", name.trim_start_matches("arg_")));
            let (term, ty) = self.term(first, &mut row);
            (title, term, ty)
        });
        // The aggregates beside it, each over its whole group.
        row.aggregates = Some(Found {
            aggregates: Vec::new(),
            keyed: true,
            order: table.order.clone(),
        });
        let items = self.items(others.iter().copied(), &mut row);
        let found = row
            .aggregates
            .take()
            .map(|f| f.aggregates)
            .unwrap_or_default();
        let gone: Vec<String> = found.iter().filter_map(agg_name).collect();
        let mut table = Self::unordered(table);
        // A key that is not a column of its own becomes one; the column whose name
        // it takes stays under another.
        let mut set = Vec::new();
        let mut per = Vec::new();
        for (n, key) in keys.iter().enumerate() {
            if key.plain {
                per.push(key.term.again());
                continue;
            }
            let hidden = format!("key::{}", n + 1);
            set.push((hidden.clone(), key.term.again()));
            per.push(Term::field(&hidden, None));
        }
        let hidden: Vec<String> = set.iter().map(|(n, _)| n.clone()).collect();
        let mut after = Vec::new();
        for (key, term) in keys.iter().zip(&per).filter(|(k, _)| !k.plain) {
            if let Some(ty) = table.find(&key.name) {
                // Not a name that a later key is about to take.
                let new = fresh(&key.name, |n| {
                    table.find(n).is_some() || keys.iter().any(|k| k.name == n)
                });
                after.push((new.clone(), Term::field(&key.name, None)));
                table.set(&new, ty);
            }
            after.push((key.name.clone(), term.again()));
            table.set(&key.name, key.ty);
        }
        let mut order = Order::default();
        // The column a name was given to is under that name alone.
        let mut replaced = None;
        if let Some((title, term, ty)) = by {
            let dir = if name == "arg_min" {
                Dir::Asc
            } else {
                Dir::Desc
            };
            let least = if name == "arg_min" {
                crate::kql::aggregate::not_empty(term.again(), ty)
            } else {
                term.again()
            };
            order.0.push((least, dir.into(), Place::Last.into()));
            let key = keys.iter().any(|k| k.name == title);
            let title = if let Some(called) = called.filter(|c| **c != *title) {
                if let Some(ty) = table.find(called) {
                    let new = fresh(called, |n| table.find(n).is_some());
                    after.push((new.clone(), Term::field(called, None)));
                    table.set(&new, ty);
                }
                if !key && reads(&term, &title) {
                    replaced = Some(title);
                }
                called.to_owned()
            } else if key {
                fresh(&title, |n| table.find(n).is_some())
            } else {
                title
            };
            if !reads(&term, &title) {
                after.push((title.clone(), term));
            }
            table.set(&title, ty);
        }
        for item in items {
            let title = fresh(&item.name, |n| table.find(n).is_some());
            table.set(&title, item.ty);
            after.push((title, item.term));
        }
        if let Some(old) = &replaced {
            table.columns.retain(|(n, _)| n != old);
            table.copies.forget(old);
        }
        let gone: Vec<String> = gone.into_iter().chain(hidden).chain(replaced).collect();
        table.with(|plan| {
            let plan = if set.is_empty() { plan } else { plan.map(set) };
            let same =
                |of: &[Term]| Keys::by(of.iter().map(Term::again).collect(), MissingKey::Same);
            let plan = if found.is_empty() {
                plan
            } else {
                plan.window(same(&per), Order::default(), Frame::All, found)
            };
            let plan = plan.keep(Limit::by(From::Engine, 1), same(&per), order);
            let plan = if after.is_empty() {
                plan
            } else {
                plan.map(after)
            };
            match (
                gone.is_empty(),
                under(plan.draft(), "node").and_then(as_text),
            ) {
                (true, _) => plan,
                (false, Some("map")) => plan.with("drop", list_of(&gone)),
                (false, _) => plan.without(gone),
            }
        })
    }
}
