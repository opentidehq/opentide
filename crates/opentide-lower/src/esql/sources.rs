//! `FROM`, `ROW`, `TS`, the subqueries of `FROM`, `FORK` and `LOOKUP JOIN`.
//!
//! Verus: pending #5242
//!
//! A `FROM` or `TS` of indices and `ROW` are proved in the frame of `staged` against
//! `stages::from_command` and `stages::row_command`: see `sources_proof`.

use opentide_core::ByteSpan;
use opentide_esql::reading::{Does, Field, Join, Pipeline, Source, Step};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::columns_proof::tidy;
#[cfg(verus_keep_ghost)]
use super::evaluated_proof::{chained, covers_eval, eval_given, eval_ok, eval_static};
use super::expr::{Column, Columns, Env, Lower};
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, extends, known_of};
use super::sorted::Pipe;
#[cfg(verus_keep_ghost)]
use super::sorted_proof::turned;
#[cfg(verus_keep_ghost)]
use super::sources_proof::{
    events_ok, from_columns, from_may, is_one_row, is_plain, lemma_gives_from, lemma_gives_row,
    lemma_row_covers, metadata_of, one_row, plain_metadata, row_start, says_ecs, writes_rows,
};
#[cfg(verus_keep_ghost)]
use super::staged::{How, gives};
#[cfg(verus_keep_ghost)]
use super::stages::{Flow, closed};
use super::value::{Ty, stored};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Keys, Plan, Term, Why};
use crate::words::{BoxRows, Clash, JoinKind, ListKey, MissingKey};

/// Whether a list has a name.
#[verus_spec(r =>
    ensures
        r == metadata_of(of@).contains(name@),
)]
fn names(of: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] of@[j])@ != name@,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i].as_str() == name {
            proof! { assert(metadata_of(of@)[i as int] == name@); }
            return true;
        }
        i += 1;
    }
    proof! {
        assert forall|j: int| 0 <= j < of@.len() implies metadata_of(of@)[j] != name@ by {
            assert(of@[j]@ != name@);
        }
    }
    false
}

/// Whether a source is of indices alone, with no metadata but `_id` and `_index`, which
/// the module's events have.
#[verus_spec(r =>
    ensures
        r == is_plain(*of),
)]
fn plain(of: &Source) -> bool {
    if of.indices.is_empty() || !of.subqueries.is_empty() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.metadata@.len(),
            forall|j: int| 0 <= j < i ==> plain_metadata((#[trigger] of.metadata@[j])@),
        decreases of.metadata@.len() - i,
    ))]
    while i < of.metadata.len() {
        if of.metadata[i].as_str() != "_id" && of.metadata[i].as_str() != "_index" {
            proof! { assert(!plain_metadata(of.metadata@[i as int]@)); }
            return false;
        }
        i += 1;
    }
    true
}

#[verus_verify]
impl Lower<'_> {
    /// `FROM` and `TS`.
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            is_plain(*of) && old(self).env.columns.0@.len() == 0 ==> {
                &&& final(self).s == old(self).s
                &&& final(self).carried == old(self).carried
                &&& final(self).last_cut == old(self).last_cut
                &&& final(self).env.series == of.is_series
                &&& final(self).aggs == old(self).aggs
                &&& cols_of(final(self).env) == from_columns(metadata_of(of.metadata@), old(self).env.ecs)
                &&& forall|h: How| #![trigger events_ok(h.t)]
                    events_ok(h.t) && says_ecs(*of, old(self).env.ecs) ==> gives(
                        r.formal(),
                        h,
                        cols_of(final(self).env),
                        of.is_series,
                        turned(Seq::empty(), from_may(h.t, *of)),
                    ) && tidy(r.formal(), h, cols_of(final(self).env))
            },
    )]
    pub(super) fn from(&mut self, of: &Source, at: ByteSpan) -> Plan {
        if !plain(of) || !self.env.columns.0.is_empty() {
            return self.many_sources(of, at);
        }
        let plan = Plan::source(&of.indices);
        proof_decl! {
            let ghost node = plan.formal();
            let ghost ecs = self.env.ecs;
            let ghost asked = metadata_of(of.metadata@);
        }
        let r = plan.at(self.s.place(at), self.s.via());
        let mut columns = Columns(Vec::new());
        proof! {
            reveal_with_fuel(known_of, 1);
            assert(known_of(columns.0@) =~= Map::<Text, super::meaning::Column>::empty());
        }
        let time = Column {
            stored: "$time".to_owned(),
            ty: Ty::Time,
            one: true,
        };
        columns.insert("@timestamp".to_owned(), time);
        if names(&of.metadata, "_id") {
            let column = Column {
                stored: "$id".to_owned(),
                ty: Ty::Text,
                one: true,
            };
            columns.insert("_id".to_owned(), column);
        }
        if names(&of.metadata, "_index") {
            let column = Column {
                stored: "$source".to_owned(),
                ty: Ty::Text,
                one: true,
            };
            columns.insert("_index".to_owned(), column);
        }
        self.env = Env {
            columns,
            open: true,
            ecs: self.env.ecs,
            clock: false,
            series: of.is_series,
        };
        proof! {
            assert(cols_of(self.env).known =~= from_columns(asked, ecs).known);
            assert(cols_of(self.env) == from_columns(asked, ecs));
            assert forall|h: How| #![trigger events_ok(h.t)]
                events_ok(h.t) && says_ecs(*of, ecs) implies gives(
                    r.formal(), h, cols_of(self.env), of.is_series,
                    turned(Seq::empty(), from_may(h.t, *of)),
                ) && tidy(r.formal(), h, cols_of(self.env)) by {
                lemma_gives_from(node, r.formal(), h, *of, ecs);
            }
        }
        r
    }

    /// A `FROM` of several inputs, or with metadata that no event has.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
    )]
    fn many_sources(&mut self, of: &Source, at: ByteSpan) -> Plan {
        let mut inputs = Vec::new();
        let mut env = std::mem::take(&mut self.env);
        env.open = true;
        env.clock = true;
        env.series = of.is_series;
        let mut set = Vec::new();
        for field in &of.metadata {
            let column = match field.as_str() {
                "_id" => Column {
                    stored: "$id".to_owned(),
                    ty: Ty::Text,
                    one: true,
                },
                "_index" => Column {
                    stored: "$source".to_owned(),
                    ty: Ty::Text,
                    one: true,
                },
                // The engine makes these; no event has them.
                _ => {
                    let of = Boxed::new(field, Why::Closed, vec![Argument::Row]);
                    set.push((stored(field), Term::boxed(of)));
                    // A document has one of each, but for the names of its ignored fields.
                    Column::made(field, Ty::Unknown, field != "_ignored")
                }
            };
            env.columns.insert(field.clone(), column);
        }
        if !of.indices.is_empty() {
            let plan = Plan::source(&of.indices).at(self.s.place(at), self.s.via());
            let plan = if set.is_empty() { plan } else { plan.map(set) };
            inputs.push((plan, env));
        }
        for sub in &of.subqueries {
            let plan = self.subquery(sub);
            inputs.push((plan, std::mem::take(&mut self.env)));
        }
        self.united(inputs)
    }

    /// `ROW`: one row, whose columns the fields set.
    #[verus_spec(r =>
        ensures
            final(self).text@ == old(self).text@,
            (final(self).aggs is None) == (old(self).aggs is None),
            extends(*old(self), *final(self)),
            final(pipe).most == Some(1u32),
            final(pipe).order == old(pipe).order,
            cols_of(old(self).env) == closed(Map::empty()) ==> exists|flags: Seq<bool>|
                #![trigger flags.len()]
                flags.len() == fields@.len() && forall|h: How|
                    #![trigger eval_static(h.t, closed(Map::empty()), fields@, flags)]
                    eval_given(h, *old(self), fields@)
                        && eval_static(h.t, closed(Map::empty()), fields@, flags)
                        && eval_ok(h.t, closed(Map::empty()), fields@, flags, one_row())
                        ==> gives(
                            r.formal(),
                            How { t: h.t, named: final(self).s.named() },
                            cols_of(final(self).env),
                            false,
                            chained(row_start(), h.t, fields@, flags, fields@.len() as nat),
                        ),
    )]
    pub(super) fn row(&mut self, at: ByteSpan, fields: &[Field], pipe: &mut Pipe) -> Plan {
        pipe.most = Some(1);
        let (columns, rows) = (Vec::new(), vec![Vec::new()]);
        proof_decl! { let ghost (named, set) = (columns@, rows@); }
        let row = Plan::values(columns, rows);
        proof! {
            assert(set[0]@.len() == 0);
            assert(writes_rows(row.formal(), named, set));
            assert(is_one_row(row.formal()));
            assert forall|h: How, flags: Seq<bool>| #[trigger]
                eval_ok(h.t, closed(Map::empty()), fields@, flags, one_row()) implies covers_eval(
                    row.formal(), h, closed(Map::empty()), fields@, flags,
                ) by {
                lemma_row_covers(row.formal(), h, fields@, flags);
            }
            assert forall|h: How| #[trigger]
                gives(row.formal(), h, closed(Map::empty()), false, row_start()) by {
                lemma_gives_row(row.formal(), h);
            }
        }
        proof_decl! {
            let ghost (start, node) = (*self, row.formal());
        }
        let r = self.eval(row, at, fields, "row");
        proof! {
            let cols = closed(Map::empty());
            if cols_of(start.env) == cols {
                let flags = choose|flags: Seq<bool>| #![trigger flags.len()]
                    flags.len() == fields@.len() && forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                        #![trigger gives(node, h, cols, series, may), eval_static(h.t, cols, fields@, flags)]
                        eval_given(h, start, fields@) && gives(node, h, cols, series, may)
                            && eval_static(h.t, cols, fields@, flags)
                            && covers_eval(node, h, cols, fields@, flags) ==> gives(
                                r.formal(), How { t: h.t, named: self.s.named() }, cols_of(self.env), series,
                                chained(may, h.t, fields@, flags, fields@.len() as nat),
                            );
                assert(flags.len() == fields@.len());
                assert forall|h: How| #![trigger eval_static(h.t, cols, fields@, flags)]
                    eval_given(h, start, fields@) && eval_static(h.t, cols, fields@, flags)
                        && eval_ok(h.t, cols, fields@, flags, one_row()) implies gives(
                            r.formal(), How { t: h.t, named: self.s.named() }, cols_of(self.env), false,
                            chained(row_start(), h.t, fields@, flags, fields@.len() as nat),
                        ) by {
                    assert(gives(node, h, cols, false, row_start()));
                }
            }
        }
        r
    }
}

#[verus_verify]
impl Lower<'_> {
    /// The first command of a query.
    #[verus_spec(r =>
        ensures
            step.does matches Does::From(of) ==> {
                &&& *final(pipe) == *old(pipe)
                &&& final(self).text@ == old(self).text@
                &&& is_plain(of) && old(self).env.columns.0@.len() == 0 ==> {
                    &&& final(self).s == old(self).s
                    &&& final(self).carried == old(self).carried
                    &&& final(self).last_cut == old(self).last_cut
                    &&& final(self).env.series == of.is_series
                    &&& final(self).aggs == old(self).aggs
                    &&& forall|h: How| #![trigger events_ok(h.t)]
                        events_ok(h.t) && says_ecs(of, old(self).env.ecs) ==> gives(
                            r.formal(),
                            h,
                            cols_of(final(self).env),
                            of.is_series,
                            turned(Seq::empty(), from_may(h.t, of)),
                        ) && tidy(r.formal(), h, cols_of(final(self).env))
                }
            },
    )]
    pub(super) fn source(&mut self, step: &Step, pipe: &mut Pipe) -> Plan {
        match &step.does {
            Does::From(of) => self.from(of, step.at),
            Does::Row(fields) => self.row(step.at, fields, pipe),
            Does::Other(of) => {
                self.env.open = true;
                let args = self.given(&of.parts);
                self.boxed_stage(step.at, &of.name, args, BoxRows::Any, Vec::new(), None)
            }
            // What is too deep to read; no other command starts a query.
            _ => {
                self.env.open = true;
                self.unread(step.at, Vec::new())
            }
        }
    }
}

impl Lower<'_> {
    /// The rows of several inputs, each column under one name.
    // unproved(pending #5242)
    pub(super) fn united(&mut self, inputs: Vec<(Plan, Env)>) -> Plan {
        let mut names: Vec<String> = Vec::new();
        for (_, env) in &inputs {
            names.extend(env.columns.list().iter().map(|(name, _)| name.clone()));
            if env.clock {
                names.push("@timestamp".to_owned());
            }
        }
        names.sort_unstable();
        names.dedup();
        let known =
            |env: &Env, name: &str| env.columns.has(name) || (env.clock && name == "@timestamp");
        let mut env = Env {
            open: inputs.iter().any(|(_, env)| env.open),
            clock: false,
            ecs: inputs.iter().all(|(_, env)| env.ecs || !env.open),
            series: inputs.iter().any(|(_, env)| env.series),
            ..Env::default()
        };
        let mut sets: Vec<Vec<(String, Term)>> = inputs.iter().map(|_| Vec::new()).collect();
        for name in names {
            let of: Vec<Option<Column>> = inputs
                .iter()
                .map(|(_, env)| known(env, &name).then(|| env.column(&name)))
                .collect();
            let there: Vec<&Column> = of.iter().flatten().collect();
            let Some(first) = there.first() else { continue };
            let same = there.iter().all(|c| c.stored == first.stored)
                && (there.len() == of.len() || first.stored == stored(&name));
            let column = Column {
                stored: if same {
                    first.stored.clone()
                } else {
                    stored(&name)
                },
                ty: if there.iter().all(|c| c.ty == first.ty)
                    && (there.len() == of.len() || !env.open)
                {
                    first.ty
                } else {
                    Ty::Unknown
                },
                one: there.iter().all(|c| c.one) && (there.len() == of.len() || !env.open),
            };
            for (set, one) in sets.iter_mut().zip(&of) {
                if let Some(one) = one.as_ref().filter(|one| one.stored != column.stored) {
                    set.push((column.stored.clone(), Term::field(&one.stored, None)));
                }
            }
            env.columns.insert(name, column);
        }
        let mut plans: Vec<Plan> = inputs
            .into_iter()
            .zip(sets)
            .map(|((plan, _), set)| if set.is_empty() { plan } else { plan.map(set) })
            .collect();
        self.env = env;
        match plans.pop() {
            Some(only) if plans.is_empty() => only,
            Some(last) => {
                plans.push(last);
                Plan::union(plans)
            }
            None => Plan::values(Vec::new(), Vec::new()),
        }
    }

    /// A query in parentheses, with columns of its own.
    // unproved(pending #5242)
    pub(super) fn subquery(&mut self, sub: &Pipeline) -> Plan {
        let indices: &[String] = match sub.steps.first().map(|step| &step.does) {
            Some(Does::From(from)) => &from.indices,
            _ => &[],
        };
        self.env = Env {
            ecs: !indices.is_empty() && opentide_ecs::indices_are_ecs(indices),
            ..Env::default()
        };
        self.pipeline(sub, None, &mut Pipe::default())
    }

    // unproved(pending #5242)
    pub(super) fn fork(&mut self, plan: Plan, of: &[Pipeline], pipe: &mut Pipe) -> Plan {
        self.carried.clear();
        pipe.order.clear();
        pipe.most = None;
        self.named += 1;
        let shared = self.s.plan(&format!("fork::{}", self.named), plan, true);
        let env = self.env.clone();
        let mut branches = Vec::new();
        for (n, branch) in of.iter().enumerate() {
            self.env = env.clone();
            self.carried.clear();
            let made = self.pipeline(branch, Some(shared.again()), &mut Pipe::default());
            let tag = Term::text(&format!("fork{}", n + 1));
            let made = made.map(vec![("_fork".to_owned(), tag)]);
            let mut after = std::mem::take(&mut self.env);
            after
                .columns
                .insert("_fork".to_owned(), Column::made("_fork", Ty::Text, true));
            branches.push((made, after));
        }
        self.carried.clear();
        self.united(branches)
    }

    /// `LOOKUP JOIN`.
    // unproved(pending #5242)
    pub(super) fn lookup(&mut self, plan: Plan, at: ByteSpan, join: &Join, rest: &[Step]) -> Plan {
        // The columns a result shows must be known: those the later commands
        // name, up to one that lists all it gives.
        let shown = rest.iter().any(|c| match &c.does {
            Does::Stats(of) => !of.is_inline,
            Does::Keep(of) => Self::patterns(of).is_some_and(|(_, patterns)| patterns.is_empty()),
            _ => false,
        });
        let (Some(lookup), true) = (&join.lookup, shown) else {
            self.env.open = true;
            self.env.ecs = false;
            self.env.columns.forget();
            let args = self.given(&join.parts);
            return self.boxed_stage(at, &join.name, args, BoxRows::Any, vec![plan], None);
        };
        let on = &lookup.on;
        let later = match (rest.first(), rest.last()) {
            (Some(first), Some(last)) => first.names.0..last.names.1,
            _ => 0..0,
        };
        let mut read: Vec<String> = self
            .names
            .get(later)
            .unwrap_or_default()
            .iter()
            .filter(|n| !n.contains('*') && !on.contains(n))
            .cloned()
            .collect();
        read.sort_unstable();
        read.dedup();
        let table = Plan::reference(
            &self.of(lookup.index),
            on.iter().chain(&read).map(|n| stored(n)).collect(),
        );
        self.named += 1;
        let own = |name: &str| format!("$lookup.{}.{name}", self.named);
        let set = on
            .iter()
            .chain(&read)
            .map(|name| (own(name), Term::field(&stored(name), None)))
            .collect();
        let table = table.project(set, Vec::new());
        let keys = on
            .iter()
            .map(|name| {
                let left = self.env.column(name).stored;
                (Term::field(&left, None), Term::field(&own(name), None))
            })
            .collect();
        let keys = Keys::By(
            keys,
            MissingKey::Alone.into(),
            Some(ListKey::Missing.into()),
        );
        let joined = Plan::join(JoinKind::Left, plan, table, keys)
            .clash(Clash::Left)
            .at(self.s.place(at), self.s.via());
        let mut set = Vec::new();
        for name in &read {
            let left = self.env.column(name);
            let right = Term::field(&own(name), None);
            let why = self.unknown("lookup", Some(name));
            set.push((
                stored(name),
                Term::open(&why, right, Term::field(&left.stored, None)),
            ));
        }
        for name in read {
            let column = Column::made(&name, Ty::Unknown, false);
            self.env.columns.insert(name, column);
        }
        joined.map(set)
    }
}
