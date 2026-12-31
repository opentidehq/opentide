//! `FROM`, `ROW`, `TS`, the subqueries of `FROM`, `FORK` and `LOOKUP JOIN`.
//!
//! Verus: pending #5242

use opentide_core::ByteSpan;
use opentide_esql::reading::{Does, Join, Pipeline, Source, Step};

use super::expr::{Column, Env, Lower};
use super::sorted::Pipe;
use super::value::{Ty, stored};
use crate::form::{Argument, Boxed, Keys, Plan, Term, Why};
use crate::words::{BoxRows, Clash, JoinKind, ListKey, MissingKey};

impl Lower<'_> {
    // unproved(pending #5242)
    pub(super) fn source(&mut self, step: &Step, pipe: &mut Pipe) -> Plan {
        match &step.does {
            Does::From(of) => self.from(of, step.at),
            Does::Row(fields) => {
                pipe.most = Some(1);
                let row = Plan::values(Vec::new(), vec![Vec::new()]);
                self.eval(row, step.at, fields, "row")
            }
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

    // unproved(pending #5242)
    pub(super) fn from(&mut self, of: &Source, at: ByteSpan) -> Plan {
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
                    Column::made(field, Ty::Unknown, true)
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
