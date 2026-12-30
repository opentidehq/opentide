//! `union`: its legs, and the columns that have several types among them.
//!
//! Verus: pending #5243

use super::columns::list_of;
use crate::form::{Plan, Term};
use crate::kql::Kql;
use crate::kql::tree::Union;
use crate::kql::types::{Columns, Table, Type};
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

impl Kql<'_> {
    /// `union`: the rows of every leg. Columns of one name and two types become
    /// two, `a_long` and `a_string`, or `a_long1` where a leg has an `a_long`.
    pub(super) fn union(&mut self, of: &Union, input: Option<Table>, at: ByteSpan) -> Table {
        let tag = of.tag.clone();
        if tag.as_deref() == Some("") {
            // The column has no name, so no module says it.
            return match input {
                Some(input) => self.unlowered("union", at, input, BoxRows::Any),
                None => self.no_table("union", at),
            };
        }
        let mut legs: Vec<(String, Table)> = Vec::new();
        if let Some(input) = input {
            legs.push(("union_arg0".to_owned(), input));
        }
        for leg in &of.legs {
            let default = format!("union_arg{}", legs.len());
            let table = self.primary(&leg.of);
            legs.push((leg.called.clone().unwrap_or(default), table));
        }
        let inner = of.inner;
        let open = legs.iter().any(|(_, t)| t.open);
        let mut all: Vec<(String, Vec<Type>)> = Vec::new();
        for (_, leg) in &legs {
            self.takes_looked_up(leg.columns.len(), all.len());
            if self.is_too_much() {
                return Self::nowhere(Plan::values(Vec::new(), Vec::new()));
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
                types.len() == 1 && legs.iter().all(|(_, t)| has(t))
            });
        }
        let split = by_type(&all, &before);
        for one in &split {
            // Who names `a` names the two that it becomes.
            if self.names.contains(&one.of) {
                self.names.insert(one.now.clone());
            }
        }
        let mut plans = Vec::new();
        for (name, leg) in legs {
            let leg = Self::unordered(leg);
            let (mut set, gone) = renamed_by_type(&leg, &all, &split);
            if let Some(tag) = &tag {
                set.push((tag.clone(), Term::text(&name)));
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
        if let Some(tag) = tag {
            columns.push((tag, Type::Str));
        }
        for (name, types) in all {
            match types.as_slice() {
                [one] => columns.push((name, *one)),
                _ => {
                    let named = split.iter().filter(|one| one.of == name);
                    columns.extend(named.map(|one| (one.now.clone(), one.ty)));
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
        if alone {
            table
        } else {
            self.never_missing(table)
        }
    }
}
