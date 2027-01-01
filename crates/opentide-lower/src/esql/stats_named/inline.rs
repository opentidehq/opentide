//! `INLINE STATS`: each row with what the aggregates give of its groups.
//!
//! Where a key may be a list, a row is in a group for each of its values. The `STATS` of the
//! same fields ([`Lower::split_stats`]) gives the groups, and each row takes those whose keys
//! are among its own.
#[cfg(verus_keep_ghost)]
mod found;

use opentide_core::ByteSpan;
use opentide_esql::reading::{Field, Says, Stats};

use super::super::expr::{Column, Columns, Env, Lower, Stands};
use super::super::value::{Val, stored};
use crate::form::{Agg, Aggregate, Keys, Op, Plan, Predicate, Term};
use crate::words::{OnEmpty, Truth};

/// A key of an `INLINE STATS`.
struct KeyOf {
    /// The column that it is.
    name: String,
    /// What it is, on a row as it comes.
    value: Val,
    /// Whether it is the column of its own name, which is there already.
    own: bool,
}

impl Lower<'_> {
    /// `INLINE STATS`, of the fields that nothing shadows.
    // unproved(pending #5242)
    pub(in crate::esql) fn inline_stats(
        &mut self,
        plan: Plan,
        stats: &Stats,
        at: ByteSpan,
    ) -> Option<Plan> {
        if self.env.series || self.aggs.is_some() {
            return None;
        }
        let kept = self.unshadowed(stats)?;
        if kept.by.len() != stats.by.len() || kept.gives.len() != stats.gives.len() {
            self.say_shadowed(stats, &kept);
        }
        let keys = self.inline_keys(&kept.by)?;
        if keys.iter().all(|key| key.value.one) {
            return self.inline_window(plan, &kept, at);
        }
        self.inline_lists(plan, &kept, keys, at)
    }

    /// The keys, each read on the rows as they come.
    // unproved(pending #5242)
    fn inline_keys(&mut self, by: &[Field]) -> Option<Vec<KeyOf>> {
        let mut keys = Vec::new();
        for field in by {
            let asked = self.asked(field)?;
            let own = match &field.value.says {
                Says::Name(Some(name)) => {
                    *name == asked.name && self.env.column(name).stored == stored(name)
                }
                _ => false,
            };
            let name = asked.name;
            let value = self.value(&field.value, Stands::default());
            keys.push(KeyOf { name, value, own });
        }
        Some(keys)
    }

    /// An `INLINE STATS` of which a key may be a list.
    // unproved(pending #5242)
    fn inline_lists(
        &mut self,
        plan: Plan,
        stats: &Stats,
        keys: Vec<KeyOf>,
        at: ByteSpan,
    ) -> Option<Plan> {
        let env = same_env(&self.env);
        self.named += 1;
        let n = self.named;
        let rows = self.s.plan(&once_name("rows", n), plan, true);
        let groups = self.split_stats(rows.again(), stats, at)?;
        let groups = self.s.plan(&once_name("groups", n), groups, true);
        let found = std::mem::replace(&mut self.env, env);
        let names = self.names_of(&stats.gives)?;
        for name in &names {
            let ty = found.column(name).ty;
            let column = Column::made(name, ty, false);
            self.env.columns.insert(name.clone(), column);
        }
        for key in &keys {
            let column = Column::made(&key.name, key.value.ty, key.value.one);
            self.env.columns.insert(key.name.clone(), column);
        }
        let place = self.s.place(at);
        let base = match keys_set(&keys) {
            Some(set) => rows.map(set).at(place, self.s.via()),
            None => rows,
        };
        let base = base.without(all_stored(&names)).at(place, self.s.via());
        let found = groups.filter(Predicate::all(meets(&keys))).group(
            Keys::None,
            gathered(&names),
            OnEmpty::Row,
        );
        Some(
            base.apply(params(&keys), found, true)
                .at(place, self.s.via()),
        )
    }

    /// The names of some fields.
    // unproved(pending #5242)
    fn names_of(&self, of: &[Field]) -> Option<Vec<String>> {
        let mut names = Vec::new();
        for field in of {
            names.push(self.asked(field)?.name);
        }
        Some(names)
    }
}

/// The same columns.
// unproved(pending #5242)
fn same_env(of: &Env) -> Env {
    let mut columns = Vec::new();
    for (name, column) in &of.columns.0 {
        let same = Column {
            stored: column.stored.clone(),
            ty: column.ty,
            one: column.one,
        };
        columns.push((name.clone(), same));
    }
    Env {
        columns: Columns(columns),
        open: of.open,
        ecs: of.ecs,
        clock: of.clock,
        series: of.series,
    }
}

/// The name of a plan that is evaluated once, by `format!`.
fn once_name(what: &str, n: usize) -> String {
    format!("{what}::{n}")
}

/// The names of the module for some columns.
// unproved(pending #5242)
fn all_stored(names: &[String]) -> Vec<String> {
    names.iter().map(|name| stored(name)).collect()
}

/// The keys that are no columns of the rows yet; none where each is.
// unproved(pending #5242)
fn keys_set(keys: &[KeyOf]) -> Option<Vec<(String, Term)>> {
    let mut set = Vec::new();
    for key in keys {
        if !key.own {
            set.push((stored(&key.name), key.value.term.again()));
        }
    }
    if set.is_empty() { None } else { Some(set) }
}

/// What the plan of the groups is asked with: the keys of a row.
// unproved(pending #5242)
fn params(keys: &[KeyOf]) -> Vec<(String, Term)> {
    let all = keys.iter();
    all.map(|key| (stored(&key.name), Term::field(&stored(&key.name), None)))
        .collect()
}

/// Whether a group is one of the row: each of its keys is among the row's, and a null is one
/// like another.
// unproved(pending #5242)
fn meets(keys: &[KeyOf]) -> Vec<Predicate> {
    let mut all = Vec::new();
    for key in keys {
        let name = stored(&key.name);
        let same = Predicate::test(
            Term::field(&name, None),
            Op::Eq(None),
            vec![Term::param(&name)],
            Truth::False,
        );
        all.push(same.both_missing(Truth::True));
    }
    all
}

/// What each of some columns has in the groups of a row, each value of a list.
// unproved(pending #5242)
fn gathered(names: &[String]) -> Vec<Aggregate> {
    let mut all = Vec::new();
    for name in names {
        let name = stored(name);
        let list = Agg::List(Term::field(&name, None));
        all.push(
            Aggregate::new(&name, list)
                .with("elements", "each")
                .with("empty", "missing"),
        );
    }
    all
}
