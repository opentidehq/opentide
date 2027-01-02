//! `STATS` and `INLINE STATS`.
//!
//! Verus: pending #5242
//!
//! `asked`, `aggregated` and the small helpers are in `stats_made`, proved.

use opentide_core::ByteSpan;
use opentide_esql::reading::{Expr, Pipeline, Says, Stats};
use vstd::prelude::*;

use super::expr::{Aggs, Column, Env, Lower, Stands, read_by};
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, extends};
#[cfg(verus_keep_ghost)]
use super::inline_proof::{window_ready, window_said};
#[cfg(verus_keep_ghost)]
use super::staged::How;
#[cfg(verus_keep_ghost)]
use super::stages::single_keys;
use super::stats_made::is_computed;
#[cfg(verus_keep_ghost)]
use super::stats_proof::stats_ready;
use super::stats_whole::keyed;
#[cfg(verus_keep_ghost)]
use super::stats_whole::{known_single, quiet_keys};
use super::value::{Ty, Val, stored};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{
    Agg, Aggregate, Argument, Boxed, Constant, Frame, Keys, Op, Order, Plan, Predicate, Term, Why,
    copy,
};
use crate::words::{Elements, MissingKey, OnEmpty, Truth};

/// What a `STATS` gives: its keys, its aggregates, and what is computed of both.
struct Grouped {
    /// The keys that are columns of the rows first, because an aggregate reads
    /// one under the name of a key.
    first: Vec<(String, Term)>,
    keys: Vec<(String, Val)>,
    aggs: Vec<Aggregate>,
    outputs: Vec<(String, Val)>,
}

/// Why a field of `STATS` whose name another one takes is left out.
pub(super) const REPLACED: &str = "another field of the same name is the column";

impl Lower<'_> {
    /// Its keys, aggregates and outputs; `None` where a part does not read.
    // unproved(pending #5242)
    fn grouped(&mut self, stats: &Stats) -> Option<Grouped> {
        let mut keys: Vec<(String, Val)> = Vec::new();
        let mut repeated = Vec::new();
        for (n, field) in stats.by.iter().enumerate() {
            let asked = self.asked(field)?;
            let value = self.value(asked.value, Stands::default());
            let column = Column::made(&asked.name, value.ty, true);
            repeated.push((asked.value.clone(), column));
            if keys.iter().any(|(name, _)| *name == asked.name) {
                for earlier in stats.by.iter().take(n) {
                    if self.asked(earlier).is_some_and(|a| a.name == asked.name) {
                        self.s.leave_out(earlier.at, REPLACED);
                    }
                }
            }
            keys.retain(|(name, _)| *name != asked.name);
            keys.push((asked.name, value));
        }
        let mut around = Env::default();
        for (name, key) in &keys {
            let column = Column::made(name, key.ty, true);
            around.columns.insert(name.clone(), column);
            if is_computed(name, key) {
                // The aggregates read the key, and not a column it hides.
                let column = Column::made(name, key.ty, key.one);
                self.env.columns.insert(name.clone(), column);
            }
        }
        let env = std::mem::replace(&mut self.env, around);
        self.aggs = Some(Box::new(Aggs {
            made: Vec::new(),
            env,
            only: None,
            keys: repeated,
            is_grouped: !stats.by.is_empty(),
        }));
        let mut outputs: Vec<(String, Val)> = Vec::new();
        let mut whole = true;
        for (n, field) in stats.gives.iter().enumerate() {
            let Some(asked) = self.asked(field) else {
                whole = false;
                break;
            };
            let stands = Stands {
                choosing: field.is_filter,
                ..Stands::default()
            };
            let only = asked.only.map(|only| self.condition_of_rows(only, stands));
            let kept = only.as_ref().map(Predicate::again);
            if let Some(aggs) = &mut self.aggs {
                aggs.only = only;
            }
            let before = self.aggs.as_ref().map_or(0, |aggs| aggs.made.len());
            let mut value = self.value(asked.value, Stands::default());
            let after = self.aggs.as_ref().map_or(0, |aggs| aggs.made.len());
            if let Some(only) = kept.filter(|_| before == after) {
                self.unfiltered(&mut value, only, field);
            }
            if outputs.iter().any(|(name, _)| *name == asked.name) {
                for earlier in stats.gives.iter().take(n) {
                    if self.asked(earlier).is_some_and(|a| a.name == asked.name) {
                        self.s.leave_out(earlier.at, REPLACED);
                    }
                }
            }
            outputs.retain(|(name, _)| *name != asked.name);
            if keys.iter().any(|(name, _)| *name == asked.name) {
                // The column is the key's.
                self.s.leave_out(field.at, REPLACED);
            } else {
                outputs.push((asked.name, value));
            }
        }
        let aggs = self.aggs.take()?;
        self.env = aggs.env;
        let mut read = Vec::new();
        for agg in &aggs.made {
            read_by(agg.draft(), &mut read);
        }
        let mut first: Vec<(String, Term)> = keys
            .iter()
            .filter(|(name, key)| is_computed(name, key))
            .map(|(name, key)| (stored(name), key.term.again()))
            .collect();
        if first.iter().all(|(name, _)| !read.contains(name)) {
            first.clear();
        }
        whole.then_some(Grouped {
            first,
            keys,
            aggs: aggs.made,
            outputs,
        })
    }

    /// Reads something over the rows that a `STATS` reads.
    // unproved(pending #5242)
    fn with_rows<T>(&mut self, read: impl FnOnce(&mut Self) -> T) -> T {
        let Some(mut aggs) = self.aggs.take() else {
            return read(self);
        };
        std::mem::swap(&mut self.env, &mut aggs.env);
        let of = read(self);
        std::mem::swap(&mut self.env, &mut aggs.env);
        self.aggs = Some(aggs);
        of
    }

    /// One more aggregate; the term that reads it.
    // unproved(pending #5242)
    fn made(&mut self, agg: Agg, how: impl FnOnce(Aggregate) -> Aggregate) -> Term {
        self.named += 1;
        let name = format!("$agg.{}", self.named);
        let mut of = how(Aggregate::new(&name, agg));
        if let Some(aggs) = &mut self.aggs {
            if let Some(only) = &aggs.only {
                // A condition of its own is read beside the query's.
                of = match crate::form::under(of.draft(), "where").map(copy) {
                    Some(own) => {
                        let both = vec![only.again(), Predicate::from_json(own)];
                        of.only(Predicate::all(both))
                    }
                    None => of.only(only.again()),
                };
            }
            aggs.made.push(of);
        }
        Term::field(&name, None)
    }

    /// An aggregate the MIR does not have: a box over the values of its
    /// arguments, collected.
    // unproved(pending #5242)
    pub(super) fn collected(&mut self, function: &str, args: &[Expr], stands: Stands) -> Val {
        let mut of = Vec::new();
        for arg in args {
            if matches!(arg.says, Says::Options | Says::Star) {
                of.push(Argument::Of(Term::text(&self.of(arg.at))));
                continue;
            }
            let value = self.with_rows(|l| l.value(arg, stands));
            of.push(Argument::Of(if value.literal() {
                value.term
            } else {
                let place = self.s.place(arg.outer);
                // Each value of a list is one, but a vector is one as a whole.
                let whole = value.ty == Ty::Vector;
                let how = |of: Aggregate| {
                    let of = if whole {
                        of
                    } else {
                        of.with("elements", "each")
                    };
                    of.at(place, &[])
                };
                self.made(Agg::List(value.term), how)
            }));
        }
        let of = Boxed::new(&function.to_ascii_uppercase(), Why::Unsupported, of);
        Val {
            term: Term::boxed(of),
            ty: Ty::Unknown,
            one: false,
        }
    }

    /// A `STATS` that [`Lower::stats`] does not make one node of.
    // unproved(pending #5242)
    pub(super) fn stats_so(&mut self, plan: Plan, stats: &Stats, at: ByteSpan) -> Option<Plan> {
        if self.env.series {
            return None;
        }
        let mut of = self.grouped(stats)?;
        let place = self.s.place(at);
        let via = self.s.via().to_vec();
        let plan = if of.first.is_empty() {
            plan
        } else {
            for (name, key) in &mut of.keys {
                key.term = Term::field(&stored(name), None);
            }
            plan.map(std::mem::take(&mut of.first)).at(place, &via)
        };
        let mut env = Env::default();
        for (name, value) in &of.keys {
            let column = Column::made(name, value.ty, true);
            env.columns.insert(name.clone(), column);
        }
        for (name, value) in &of.outputs {
            let column = Column::made(name, value.ty, value.one);
            env.columns.insert(name.clone(), column);
        }
        let lists = of.keys.iter().any(|(_, key)| !key.one);
        let names: Vec<String> = of.keys.iter().map(|(name, _)| stored(name)).collect();
        let keys = keyed(
            of.keys
                .into_iter()
                .map(|(name, key)| (stored(&name), key.term))
                .collect(),
            lists,
        );
        let input = self.s.eased(plan);
        let grouped = match direct(of.aggs, &of.outputs) {
            Ok(aggs) => input.group(keys, aggs, OnEmpty::Row).at(place, &via),
            Err(aggs) => {
                let set = of
                    .outputs
                    .into_iter()
                    .map(|(name, value)| (stored(&name), value.term))
                    .collect();
                input
                    .group(keys, aggs, OnEmpty::Row)
                    .at(place, &via)
                    .project(set, names)
                    .at(place, &via)
            }
        };
        self.env = env;
        Some(grouped)
    }

    /// `x IN (FROM …)`: whether a value is in the one column of another query.
    // unproved(pending #5242)
    pub fn in_subquery(&mut self, left: Val, sub: &Pipeline) -> Predicate {
        let aggs = self.aggs.take();
        let env = std::mem::take(&mut self.env);
        let carried = std::mem::take(&mut self.carried);
        let (plan, _) = self.subquery(sub);
        let inner = std::mem::replace(&mut self.env, env);
        self.carried = carried;
        self.aggs = aggs;
        let ([(_, column)], false) = (inner.columns.list(), inner.open) else {
            let of = Boxed::new("IN", Why::Unsupported, vec![Argument::Of(left.term)]);
            let place = self.s.place(sub.at);
            return Predicate::truth(Term::boxed(of).at(place, self.s.via()));
        };
        let read = || Term::field(&column.stored, None);
        self.named += 1;
        let missing = Predicate::not(Predicate::present(read()));
        let found = plan.group(
            Keys::None,
            vec![
                Aggregate::new("rows", Agg::Rows),
                Aggregate::new("nulls", Agg::Rows).only(missing),
                Aggregate::new("values", Agg::Set(read())).with("elements", "each"),
            ],
            OnEmpty::Row,
        );
        let found = self.s.plan(&format!("in::{}", self.named), found, true);
        let more = |column: &str| {
            let zero = vec![Term::constant(Constant::Int(0))];
            let of = Term::scalar(found.again(), column);
            Predicate::test(of, Op::Gt, zero, Truth::False)
        };
        // A list equals nothing here, and its elements must not be asked for.
        let left = if left.one {
            left.term
        } else {
            let size = Term::call("size", vec![left.term.again()]);
            let one = vec![Term::constant(Constant::Int(1))];
            let one = Predicate::test(size, Op::Eq(None), one, Truth::False);
            Term::choose(vec![(one, left.term)], None)
        };
        let values = Term::scalar(found.again(), "values");
        let is = Predicate::test(left, Op::Eq(None), vec![values], Truth::Unknown)
            .elements(Elements::Any);
        let unknown = Predicate::all(vec![more("nulls"), Predicate::literal(Truth::Unknown)]);
        Predicate::all(vec![more("rows"), Predicate::some_of(vec![is, unknown])])
    }
}

#[verus_verify]
impl Lower<'_> {
    /// An `INLINE STATS` of which no key is a list: a row is in one group.
    ///
    /// Where the meaning says that each key is single: the rows of `inline_command`, each with
    /// what its groups give, in the order of the `SORT` before.
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            extends(*old(self), *final(self)),
            old(self).aggs is None ==> final(self).aggs is None && final(self).carried == old(self).carried,
            old(self).aggs is None && !old(self).env.series && stats.gives@.len() > 0 ==> {
                &&& r is None && known_single(cols_of(old(self).env), stats.by@) ==> forall|h: How|
                    !#[trigger] window_ready(h, *old(self), plan.formal(), *stats)
                &&& r is Some && single_keys(cols_of(old(self).env), stats.by@) ==> window_said(
                    *old(self), *final(self), plan.formal(), *stats, r->0.formal(),
                )
            },
    )]
    pub(super) fn inline_window(
        &mut self,
        plan: Plan,
        stats: &Stats,
        at: ByteSpan,
    ) -> Option<Plan> {
        if self.env.series || self.aggs.is_some() || !self.is_one_node(stats) {
            proof! {
                if self.aggs is None && !self.env.series {
                    assert forall|h: How| !#[trigger] window_ready(h, *self, plan.formal(), *stats) by {
                        if window_ready(h, *self, plan.formal(), *stats) {
                            assert(h.t.text == self.text@);
                            assert(stats_ready(h.t, cols_of(self.env), *stats));
                            assert(quiet_keys(h.t, cols_of(self.env), *stats));
                        }
                    }
                }
            }
            return self.window_otherwise(plan, stats, at);
        }
        self.one_window(plan, stats, at)
    }

    /// An `INLINE STATS` that is not one node over the rows as they are: an aggregate of it
    /// names a computed key, or a name is taken twice. Nothing is claimed of what it gives.
    /// No query that `window_ready` is said of comes here.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            extends(*old(self), *final(self)),
            old(self).aggs is None ==> final(self).aggs is None,
            final(self).carried == old(self).carried,
    )]
    fn window_otherwise(&mut self, plan: Plan, stats: &Stats, at: ByteSpan) -> Option<Plan> {
        let of = self.grouped(stats)?;
        let place = self.s.place(at);
        let via = self.s.via().to_vec();
        // A key that is an expression is a column of the rows too.
        let mut set = Vec::new();
        for (name, key) in &of.keys {
            if is_computed(name, key) {
                set.push((stored(name), key.term.again()));
            }
        }
        let computed = |name: &str| Term::field(&stored(name), None);
        let plan = if set.is_empty() {
            plan
        } else {
            plan.map(set).at(place, &via)
        };
        for (name, key) in &of.keys {
            let column = Column::made(name, key.ty, key.one);
            self.env.columns.insert(name.clone(), column);
        }
        let keys = of.keys.iter().map(|(name, _)| computed(name)).collect();
        let keys = Keys::by(keys, MissingKey::Same);
        let mut set = Vec::new();
        for (name, value) in of.outputs {
            self.env
                .columns
                .insert(name.clone(), Column::made(&name, value.ty, value.one));
            set.push((stored(&name), value.term));
        }
        let plan = if of.aggs.is_empty() {
            plan
        } else {
            plan.window(keys, Order::default(), Frame::All, of.aggs)
                .at(place, &via)
        };
        Some(plan.map(set).at(place, &via))
    }
}

/// The aggregates under the names the query gives them, where each output is one
/// of them and nothing more.
fn direct(
    aggs: Vec<Aggregate>,
    outputs: &[(String, Val)],
) -> Result<Vec<Aggregate>, Vec<Aggregate>> {
    let columns: Vec<Option<&str>> = outputs.iter().map(|(_, value)| value.column()).collect();
    let mut names = Vec::new();
    for agg in &aggs {
        let own = match crate::form::under(agg.draft(), "name").map(|n| &n.kind) {
            Some(opentide_mir::Kind::Str(own)) => own.as_str(),
            _ => return Err(aggs),
        };
        let mut of = columns.iter().enumerate().filter(|(_, c)| **c == Some(own));
        match (of.next(), of.next()) {
            (Some((n, _)), None) => names.push(stored(&outputs[n].0)),
            _ => return Err(aggs),
        }
    }
    if names.len() != outputs.len() {
        return Err(aggs);
    }
    Ok(aggs
        .into_iter()
        .zip(names)
        .map(|(agg, name)| agg.with("name", name.as_str()))
        .collect())
}
