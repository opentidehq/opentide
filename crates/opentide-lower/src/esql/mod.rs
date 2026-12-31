//! ES|QL (#4520): a pipeline of commands. Its profile is
//! `data/catalogs/esql/mir/`.
//!
//! It reads [`opentide_esql::reading`], plain data. The query's text gives the names of
//! boxes and of unnamed columns, and says whether two parts are written the same.
//!
//! Verus: pending #5242

mod among;
#[cfg(verus_keep_ghost)]
mod among_proof;
mod arithmetic;
#[cfg(verus_keep_ghost)]
mod arithmetic_proof;
#[cfg(verus_keep_ghost)]
mod array_proof;
mod call;
#[cfg(verus_keep_ghost)]
mod case_proof;
mod cased;
#[cfg(verus_keep_ghost)]
mod cased_proof;
mod coded;
mod compared;
#[cfg(verus_keep_ghost)]
mod compared_proof;
#[cfg(verus_keep_ghost)]
mod compared_said;
mod condition;
#[cfg(verus_keep_ghost)]
mod condition_proof;
mod dates;
#[cfg(verus_keep_ghost)]
mod dates_proof;
mod expr;
#[cfg(verus_keep_ghost)]
mod expr_proof;
#[cfg(verus_keep_ghost)]
mod fits;
#[cfg(verus_keep_ghost)]
mod like_proof;
mod lists;
#[cfg(verus_keep_ghost)]
mod lists_proof;
mod matched;
#[cfg(verus_keep_ghost)]
mod matched_proof;
#[cfg(verus_keep_ghost)]
mod meaning;
mod once;
#[cfg(verus_keep_ghost)]
mod once_proof;
mod outline;
mod same;
#[cfg(verus_keep_ghost)]
mod stages;
mod stats;
mod texts;
#[cfg(verus_keep_ghost)]
mod texts_proof;
pub(crate) mod value;
mod widened;

use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_esql::reading::{
    self, Command, Does, Expr, Field, Grok, Join, Key, Other, Pattern, Pipeline, Query, Rename,
    Says, Source, Step,
};

use self::expr::{Column, Columns, Env, Lower, Rank, Stands, in_32_bits, pure, read_by};
use self::stats::end;
use self::value::{Ty, Val, grok, stored};
use crate::form::{
    Argument, Boxed, Constant, From, Keys, Limit, Op, Order, Plan, Predicate, Term, Why, under,
};
use crate::profile::{Lowers, Profile};
use crate::session::{Lowered, Refused, Session};
use crate::words::{
    BoxRows, Case, Clash, Dialect, Dir, DropKeep, JoinKind, ListKey, Maps, MissingKey, Place, Truth,
};

/// The columns that `IP_LOCATION`, without options, sets under its target.
const PLACE: &[&str] = &[
    "country_iso_code",
    "country_name",
    "continent_name",
    "region_iso_code",
    "region_name",
    "city_name",
    "location",
];

/// The columns that `URI_PARTS` sets under its target.
const URI: &[&str] = &[
    "domain",
    "fragment",
    "path",
    "extension",
    "port",
    "query",
    "scheme",
    "user_info",
    "username",
    "password",
];

/// The columns that `REGISTERED_DOMAIN` sets under its target.
const DOMAIN: &[&str] = &[
    "domain",
    "registered_domain",
    "top_level_domain",
    "subdomain",
];

/// The columns that `USER_AGENT`, without options, sets under its target.
const AGENT: &[&str] = &[
    "name",
    "version",
    "os.name",
    "os.version",
    "os.full",
    "device.name",
];

/// How many rows a query gives that states no `LIMIT`.
const DEFAULT_ROWS: u32 = 1_000;
/// How many one gives at most.
const MOST_ROWS: u32 = 10_000;

/// What ES|QL means.
static PROFILE: LazyLock<Profile> = LazyLock::new(|| {
    Profile::read(&[
        opentide_dataset::text!("data/catalogs/esql/mir/answers.toml"),
        opentide_dataset::text!("data/catalogs/esql/mir/functions.toml"),
    ])
    .unwrap_or_else(|wrong| unreachable!("a test reads the profile: {wrong}"))
});

/// The profile of the language.
#[must_use]
pub fn profile() -> &'static Profile {
    &PROFILE
}

/// What is known of a query beside its text.
#[derive(Debug, Clone, Copy, Default)]
pub struct Context {
    /// The `LIMIT` the rule's platform puts after every query, one with a
    /// `LIMIT` of its own too. Elastic Security's is the rule's `max_signals`
    /// and one (Kibana 9.5: `<query> | limit <max_signals + 1>`). It stands in
    /// the place of the engine's own.
    pub limit: Option<u32>,
}

/// An ES|QL query as a module.
///
/// # Errors
///
/// When it does not parse, or is no query.
// unproved(pending #5242)
pub fn lower(source: &str, context: Context) -> Result<Lowered, Refused> {
    let query = match reading::read(source) {
        Err(unread) => return Err(Refused::Syntax(Some(unread.at), unread.says)),
        Ok(None) => return Err(Refused::Empty),
        Ok(Some(query)) => query,
    };
    if source.len() > i32::MAX as usize {
        return Err(Refused::Long);
    }
    let mut s = Session::new(profile(), source);
    outline::told(&mut s, source);
    let ecs = match query.main.steps.first().map(|step| &step.does) {
        Some(Does::From(of)) if of.subqueries.is_empty() => {
            opentide_ecs::indices_are_ecs(&of.indices)
        }
        _ => false,
    };
    let mut lower = Lower {
        s,
        text: source,
        names: &query.names,
        env: Env {
            ecs,
            ..Env::default()
        },
        aggs: None,
        named: 0,
        narrow: false,
        carried: Vec::new(),
        last_cut: context.limit.unwrap_or(DEFAULT_ROWS),
    };
    let mut pipe = Pipe::default();
    let main = lower.pipeline(&query.main, None, &mut pipe);
    let main = lower.cut(main, &query, &mut pipe, context);
    // The result has these under the query's own names.
    let mut shown: Vec<(String, Term)> = Vec::new();
    for (name, column) in lower.env.columns.list() {
        if column.stored != stored(name) {
            shown.push((stored(name), Term::field(&column.stored, None)));
        }
    }
    shown.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    let main = if shown.is_empty() {
        main
    } else {
        main.map(shown)
    };
    // A setting changes what the whole query means.
    let main = query.settings.iter().fold(main, |main, set| {
        let args = vec![Argument::Of(Term::text(&lower.of(*set)))];
        Plan::boxed(
            Boxed::new("SET", Why::Unsupported, args),
            vec![main],
            BoxRows::Any,
        )
        .at(*set, &[])
    });
    if lower.narrow {
        lower.s.bound(
            "integer",
            Limit::by(From::Engine, i32::MAX.unsigned_abs()),
            "Elasticsearch gives null for a result of `integer` numbers past 32 bits; the module's numbers have 64.",
        );
    }
    lower.s.finish_boxing(main)
}

/// What a pipeline has at one point beside its columns.
#[derive(Default)]
struct Pipe {
    /// The columns a `SORT` put its keys in, which the next cut reads.
    order: Vec<(String, Dir, Place)>,
    /// The most rows there can be.
    most: Option<u32>,
}

impl Pipe {
    // unproved(pending #5242)
    fn order(&self) -> Order {
        Order(
            self.order
                .iter()
                .map(|(name, dir, place)| (Term::field(name, None), (*dir).into(), (*place).into()))
                .collect(),
        )
    }

    // unproved(pending #5242)
    fn at_most(&mut self, n: u32) {
        self.most = Some(self.most.map_or(n, |most| most.min(n)));
    }
}

impl Lower<'_> {
    /// Commands one after another. The first is the source, where no plan is
    /// given.
    // unproved(pending #5242)
    fn pipeline(&mut self, of: &Pipeline, input: Option<Plan>, pipe: &mut Pipe) -> Plan {
        let mut plan = input;
        for (n, step) in of.steps.iter().enumerate() {
            let rest = of.steps.get(n + 1..).unwrap_or_default();
            let made = match plan.take() {
                None => self.source(step, pipe),
                Some(plan) => self.command(plan, step, rest, pipe),
            };
            let made = made.at(self.s.place(step.at), self.s.via());
            plan = Some(self.s.eased(made));
        }
        plan.unwrap_or_else(|| Plan::values(Vec::new(), Vec::new()))
    }

    /// A query in parentheses, with columns of its own.
    // unproved(pending #5242)
    fn subquery(&mut self, sub: &Pipeline) -> Plan {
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
    fn source(&mut self, step: &Step, pipe: &mut Pipe) -> Plan {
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
    fn from(&mut self, of: &Source, at: ByteSpan) -> Plan {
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
    fn united(&mut self, inputs: Vec<(Plan, Env)>) -> Plan {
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

    // unproved(pending #5242)
    #[expect(clippy::too_many_lines, reason = "one arm for each command")]
    fn command(&mut self, plan: Plan, step: &Step, rest: &[Step], pipe: &mut Pipe) -> Plan {
        match &step.does {
            Does::Where(condition) => {
                let chooses = Stands {
                    choosing: true,
                    ..Stands::default()
                };
                let condition = self.condition(condition, chooses);
                plan.filter(condition)
            }
            Does::Eval(fields) => self.eval(plan, step.at, fields, "eval"),
            Does::Keep(patterns) => self.keep_columns(plan, step.at, patterns),
            Does::Drop(patterns) => self.drop_columns(plan, step.at, patterns),
            Does::Rename(clauses) => self.rename(plan, step.at, clauses),
            Does::Sort(keys) => self.sort(plan, step.at, keys, rest, pipe),
            Does::Limit(count, keys) => self.limit(plan, count, keys, pipe),
            Does::Stats(of) => {
                self.carried.clear();
                pipe.order.clear();
                let again = plan.again();
                let made = if of.is_inline {
                    self.inline_stats(plan, of, step.at)
                } else {
                    self.stats(plan, of, step.at)
                };
                if !of.is_inline {
                    let alone = of.by.is_empty();
                    pipe.most = alone.then_some(1).or(pipe.most.filter(|_| false));
                }
                made.unwrap_or_else(|| {
                    self.env = Env {
                        open: true,
                        ..Env::default()
                    };
                    let name = if of.is_inline {
                        "inline stats"
                    } else {
                        "stats"
                    };
                    let fields = of.gives.iter().chain(&of.by);
                    let args = self.texts(fields.map(|field| field.at));
                    self.boxed_stage(step.at, name, args, BoxRows::Any, vec![again], None)
                })
            }
            Does::Expand(of) => {
                pipe.most = None;
                let Says::Name(Some(column)) = &of.says else {
                    let args = vec![Argument::Of(self.value(of, Stands::default()).term)];
                    let inputs = vec![plan];
                    return self.boxed_stage(
                        step.at,
                        "mv_expand",
                        args,
                        BoxRows::Any,
                        inputs,
                        None,
                    );
                };
                let mut of = self.env.column(column);
                let own = stored(column);
                let plan = plan.expand(
                    vec![(of.stored.clone(), own.clone())],
                    DropKeep::Keep,
                    DropKeep::Keep,
                    Maps::One,
                );
                of.stored = own;
                of.one = true;
                self.env.columns.insert(column.clone(), of);
                plan
            }
            Does::Grok(of) => self.grok(plan, step.at, of),
            Does::Fork(branches) => self.fork(plan, branches, pipe),
            Does::Join(of) => {
                pipe.most = None;
                self.lookup(plan, step.at, of, rest)
            }
            Does::Dedup if !self.env.open => {
                let mut columns: Vec<_> = self.env.columns.list().iter().map(|(_, c)| c).collect();
                columns.sort_unstable_by(|a, b| a.stored.cmp(&b.stored));
                let keys = columns
                    .iter()
                    .map(|c| Term::field(&c.stored, None))
                    .collect();
                plan.keep(
                    Limit::by(From::Engine, 1),
                    Keys::by(keys, MissingKey::Same),
                    Order::default(),
                )
            }
            Does::Dedup => {
                let set = Some(Vec::new());
                self.boxed_stage(step.at, "dedup", Vec::new(), BoxRows::Some, vec![plan], set)
            }
            Does::Other(of) => self.other(plan, step.at, of, pipe),
            // What is too deep to read; a source stands only first.
            Does::Deep | Does::From(_) | Does::Row(_) => {
                pipe.most = None;
                pipe.order.clear();
                self.carried.clear();
                self.env = Env {
                    open: true,
                    ..Env::default()
                };
                self.unread(step.at, vec![plan])
            }
        }
    }

    /// Commands that are not read, as a box of their text.
    // unproved(pending #5242)
    fn unread(&mut self, at: ByteSpan, inputs: Vec<Plan>) -> Plan {
        let text = self.of(at);
        self.boxed_stage(at, &text, Vec::new(), BoxRows::Any, inputs, None)
    }

    /// The commands that are boxes, with the columns each sets.
    // unproved(pending #5242)
    fn other(&mut self, plan: Plan, at: ByteSpan, of: &Other, pipe: &mut Pipe) -> Plan {
        let under_target = |columns: &[&str]| {
            let target = of.target.as_ref()?;
            Some(
                columns
                    .iter()
                    .map(|c| format!("{target}.{c}"))
                    .collect::<Vec<_>>(),
            )
        };
        let sets = match of.kind {
            Command::IpLocation if !of.has_options => under_target(PLACE),
            Command::UriParts => under_target(URI),
            Command::RegisteredDomain => under_target(DOMAIN),
            Command::UserAgent if !of.has_options => under_target(AGENT),
            Command::Completion => match (of.is_assigned, &of.target) {
                (true, target) => target.clone().map(|t| vec![t]),
                (false, _) => Some(vec!["completion".to_owned()]),
            },
            Command::Enrich | Command::Dissect => of.sets.clone(),
            Command::ChangePoint if !of.has_as => {
                Some(vec!["type".to_owned(), "pvalue".to_owned()])
            }
            Command::Sample => Some(Vec::new()),
            _ => None,
        };
        let rows = match of.kind {
            Command::Sample => BoxRows::Some,
            Command::Else => BoxRows::Any,
            _ => BoxRows::Each,
        };
        // These leave the other columns and the order as they are.
        if matches!(of.kind, Command::Else) {
            pipe.most = None;
            pipe.order.clear();
            self.carried.clear();
            self.env = Env {
                open: true,
                ..Env::default()
            };
        }
        let args = self.given(&of.parts);
        self.boxed_stage(at, &of.name, args, rows, vec![plan], sets)
    }

    /// Parts of a command as the arguments of a box.
    // unproved(pending #5242)
    fn given(&mut self, parts: &[reading::Given]) -> Vec<Argument> {
        parts
            .iter()
            .map(|part| {
                Argument::Of(match part {
                    reading::Given::Value(of) => self.value(of, Stands::default()).term,
                    reading::Given::Text(at) => Term::text(&self.of(*at)),
                })
            })
            .collect()
    }

    /// The texts of parts of a command as the arguments of a box.
    // unproved(pending #5242)
    fn texts(&self, parts: impl Iterator<Item = ByteSpan>) -> Vec<Argument> {
        parts
            .map(|at| Argument::Of(Term::text(&self.of(at))))
            .collect()
    }

    /// A stage as a box, with what its row says of it and the columns it sets.
    // unproved(pending #5242)
    fn boxed_stage(
        &mut self,
        at: ByteSpan,
        called: &str,
        args: Vec<Argument>,
        rows: BoxRows,
        inputs: Vec<Plan>,
        sets: Option<Vec<String>>,
    ) -> Plan {
        let row = self.s.profile.row("command", called);
        let name = called.to_ascii_uppercase();
        let of = match row.map(|row| &row.lowers) {
            Some(Lowers::Box(says)) => says.of(&name, args),
            _ => Boxed::new(&name, Why::Unsupported, args),
        };
        let place = self.s.place(at);
        let made = Plan::boxed(of, inputs, rows).at(place, self.s.via());
        let Some(sets) = sets else { return made };
        for name in &sets {
            let column = Column::made(name, Ty::Unknown, false);
            self.env.columns.insert(name.clone(), column);
        }
        made.sets(sets.iter().map(|name| stored(name)).collect())
    }

    // unproved(pending #5242)
    fn eval(&mut self, plan: Plan, at: ByteSpan, fields: &[Field], called: &str) -> Plan {
        let Some(assigned) = self.assigned(fields) else {
            let args = self.texts(fields.iter().map(|field| field.at));
            return self.boxed_stage(at, called, args, BoxRows::Any, vec![plan], None);
        };
        let place = self.s.place(at);
        let mut plan = plan;
        let mut batch: Vec<(String, Term)> = Vec::new();
        for (name, value) in assigned {
            let value = self.value(value, Stands::default());
            let mut read = Vec::new();
            read_by(value.term.draft(), &mut read);
            let own = stored(&name);
            // One map reads its input row, so what reads a new column is another.
            if batch
                .iter()
                .any(|(set, _)| *set == own || read.contains(set))
            {
                let set = std::mem::take(&mut batch);
                plan = plan.map(set).at(place, self.s.via());
                plan = self.s.eased(plan);
            }
            let column = Column::made(&name, value.ty, value.one);
            self.env.columns.insert(name, column);
            batch.push((own, value.term));
        }
        plan.map(batch)
    }

    /// Whether a name fits a pattern: the texts between its stars.
    // unproved(pending #5242)
    fn fits(name: &str, pattern: &[String]) -> bool {
        let Some((first, pieces)) = pattern.split_first() else {
            return false;
        };
        let Some(mut rest) = name.strip_prefix(first.as_str()) else {
            return false;
        };
        let Some((last, pieces)) = pieces.split_last() else {
            return rest.is_empty();
        };
        for piece in pieces {
            match rest.split_once(piece.as_str()) {
                Some((_, after)) => rest = after,
                None => return false,
            }
        }
        rest.ends_with(last.as_str())
    }

    /// The names and the patterns a command lists, a pattern as the texts between its stars;
    /// `None` where one has a parameter.
    // unproved(pending #5242)
    fn patterns(of: &[Pattern]) -> Option<(Vec<String>, Vec<Vec<String>>)> {
        let (mut names, mut patterns) = (Vec::new(), Vec::new());
        for one in of {
            let name = one.name.clone()?;
            if one.pieces.len() > 1 {
                patterns.push(one.pieces.clone());
            } else {
                names.push(name);
            }
        }
        Some((names, patterns))
    }

    // unproved(pending #5242)
    fn keep_columns(&mut self, plan: Plan, at: ByteSpan, of: &[Pattern]) -> Plan {
        let Some((mut names, patterns)) = Self::patterns(of) else {
            let args = self.texts(of.iter().map(|one| one.at));
            return self.boxed_stage(at, "keep", args, BoxRows::Each, vec![plan], None);
        };
        let seen: Vec<String> = (self.env.columns.list().iter())
            .map(|(name, _)| name.clone())
            .collect();
        let clock = (self.env.clock && !self.env.columns.has("@timestamp"))
            .then(|| "@timestamp".to_owned());
        for name in seen.into_iter().chain(clock) {
            if patterns.iter().any(|p| Self::fits(&name, p)) {
                names.push(name);
            }
        }
        names.sort_unstable();
        names.dedup();
        let every = patterns.iter().any(|p| p.iter().all(String::is_empty));
        let columns: Vec<(String, Column)> = names
            .into_iter()
            .map(|name| {
                let column = self.env.column(&name);
                (name, column)
            })
            .collect();
        let mut set = Vec::new();
        let mut keep: Vec<String> = Vec::new();
        for (name, column) in &columns {
            if column.stored == stored(name) {
                keep.push(column.stored.clone());
            } else {
                set.push((stored(name), Term::field(&column.stored, None)));
            }
        }
        let open = self.env.open && !patterns.is_empty();
        self.env.open = open;
        self.env.clock = false;
        let mut shown = Columns::default();
        for (name, column) in columns {
            let made = Column::made(&name, column.ty, column.one);
            shown.insert(name, made);
        }
        self.env.columns = shown;
        if every && open {
            let plan = if set.is_empty() { plan } else { plan.map(set) };
            return if plan_is_at(&plan) {
                plan.map(Vec::new())
            } else {
                plan
            };
        }
        keep.extend(self.carried.iter().cloned());
        let plan = plan.project(set, keep);
        if open {
            plan.with("keep_like", names_of(&like(&patterns)))
        } else {
            plan
        }
    }

    // unproved(pending #5242)
    fn drop_columns(&mut self, plan: Plan, at: ByteSpan, of: &[Pattern]) -> Plan {
        let Some((names, patterns)) = Self::patterns(of) else {
            let args = self.texts(of.iter().map(|one| one.at));
            return self.boxed_stage(at, "drop", args, BoxRows::Each, vec![plan], None);
        };
        let gone = |name: &str| {
            names.iter().any(|n| n == name) || patterns.iter().any(|p| Self::fits(name, p))
        };
        if gone("@timestamp") {
            self.env.clock = false;
        }
        let mut drop: Vec<String> = names.iter().map(|n| stored(n)).collect();
        let mut left = Columns::default();
        for (name, column) in self.env.columns.list() {
            if !gone(name) {
                left.insert(name.clone(), column.clone());
            } else if column.stored == stored(name) && !drop.contains(&column.stored) {
                drop.push(column.stored.clone());
            }
        }
        self.env.columns = left;
        drop.sort_unstable();
        let plan = plan.without(drop);
        if self.env.open && !patterns.is_empty() {
            return plan.with("drop_like", names_of(&like(&patterns)));
        }
        plan
    }

    // unproved(pending #5242)
    fn rename(&mut self, plan: Plan, at: ByteSpan, clauses: &[Rename]) -> Plan {
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut drop: Vec<String> = Vec::new();
        let mut now: Vec<(String, Column)> = Vec::new();
        for clause in clauses {
            let Some((old, new)) = &clause.names else {
                let args = self.texts(clauses.iter().map(|one| one.at));
                return self.boxed_stage(at, "rename", args, BoxRows::Any, vec![plan], None);
            };
            let from = now
                .iter()
                .position(|(name, _)| name == old)
                .map(|at| now.remove(at).1)
                .unwrap_or_else(|| self.env.column(old));
            drop.push(stored(old));
            if old == "@timestamp" {
                self.env.clock = false;
            }
            self.env.columns.remove(old);
            now.retain(|(name, _)| name != new);
            now.push((new.clone(), from));
        }
        for (name, from) in now {
            set.push((stored(&name), Term::field(&from.stored, None)));
            self.env
                .columns
                .insert(name.clone(), Column::made(&name, from.ty, from.one));
        }
        drop.retain(|name| set.iter().all(|(own, _)| own != name));
        drop.sort_unstable();
        drop.dedup();
        plan.map(set).with("drop", names_of(&drop))
    }

    // unproved(pending #5242)
    fn sort(
        &mut self,
        plan: Plan,
        at: ByteSpan,
        keys: &[Key],
        rest: &[Step],
        pipe: &mut Pipe,
    ) -> Plan {
        let next = rest.iter().find(|c| {
            matches!(
                c.does,
                Does::Limit(..)
                    | Does::Stats(_)
                    | Does::Sort(_)
                    | Does::Fork(_)
                    | Does::Join(_)
                    | Does::Expand(_)
            )
        });
        let because = match next.map(|c| &c.does) {
            Some(Does::Sort(_)) => Some("Another SORT follows before anything reads the order."),
            Some(Does::Stats(_)) => Some("An aggregation reads no order."),
            Some(Does::Fork(_) | Does::Join(_)) => {
                Some("Nobody says that the next command keeps the order.")
            }
            None if pipe.most.is_some_and(|most| most <= self.last_cut) => {
                Some("It orders the rows a result shows, and cuts none.")
            }
            _ => None,
        };
        self.carried.clear();
        pipe.order.clear();
        if let Some(because) = because {
            self.s.leave_out(at, because);
            return plan;
        }
        let mut set = Vec::new();
        for key in keys {
            let dir = if key.is_descending {
                Dir::Desc
            } else {
                Dir::Asc
            };
            let place = key
                .nulls_first
                .map(|first| if first { Place::First } else { Place::Last });
            let by = self.value(&key.by, Stands::default());
            let place = place.unwrap_or(if matches!(dir, Dir::Asc) {
                Place::Last
            } else {
                Place::First
            });
            self.named += 1;
            let name = format!("$sort.{}", self.named);
            let last = matches!(dir, Dir::Desc);
            let boxed = Term::boxed(pure("order of the field's type", vec![by.term.again()]));
            let term = match self.rank(&by) {
                Rank::Other if by.ty == Ty::Ip && by.one => {
                    // These come before every IPv4 address.
                    let own = format!("$sort.{}.low", self.named);
                    let low = Predicate::test(
                        by.term.again(),
                        Op::Cidr,
                        vec![Term::text("::/80")],
                        Truth::Unknown,
                    );
                    let number = |n| Term::constant(Constant::Int(n));
                    let there = Predicate::present(by.term.again());
                    let low = Term::choose(vec![(low, number(0)), (there, number(1))], None);
                    set.push((own.clone(), low));
                    self.carried.push(own.clone());
                    pipe.order.push((own, dir, place));
                    by.term
                }
                rank => rank.choose(end(by, last), boxed),
            };
            set.push((name.clone(), term));
            self.carried.push(name.clone());
            pipe.order.push((name, dir, place));
        }
        plan.map(set)
    }

    // unproved(pending #5242)
    fn limit(&mut self, plan: Plan, count: &Expr, keys: &[Expr], pipe: &mut Pipe) -> Plan {
        let count = self.value(count, Stands::default());
        let Some(count) = count.int().and_then(|n| u32::try_from(n).ok()) else {
            let args = vec![Argument::Of(count.term)];
            let of = Boxed::new("LIMIT", Why::Unresolved, args);
            return Plan::boxed(of, vec![plan], BoxRows::Some).sets(Vec::new());
        };
        let keys: Vec<Val> = (keys.iter())
            .map(|n| self.value(n, Stands::default()))
            .collect();
        if keys.is_empty() {
            pipe.at_most(count);
        }
        let keys = Keys::by(keys.into_iter().map(|k| k.term).collect(), MissingKey::Same);
        plan.keep(Limit::stated(count), keys, pipe.order())
    }

    /// The limit that ends every query: the rule's, or the engine's.
    // unproved(pending #5242)
    fn cut(&mut self, plan: Plan, query: &Query, pipe: &mut Pipe, context: Context) -> Plan {
        let (most, from) = match (context.limit, query.is_limited) {
            (Some(most), _) if most <= MOST_ROWS => (most, From::Rule),
            (Some(_), _) | (None, true) => (MOST_ROWS, From::Engine),
            (None, false) => (DEFAULT_ROWS, From::Default),
        };
        if pipe.most.is_some_and(|rows| rows <= most) {
            return plan;
        }
        plan.keep(Limit::by(from, most), Keys::None, pipe.order())
    }

    /// `GROK` with one pattern.
    // unproved(pending #5242)
    fn grok(&mut self, plan: Plan, at: ByteSpan, command: &Grok) -> Plan {
        let pattern = self.string(&command.pattern).unwrap_or_default();
        let Some(read) = grok(&pattern) else {
            let first = if command.is_value {
                self.value(&command.of, Stands::default()).term
            } else {
                Term::text(&self.of(command.of.outer))
            };
            let pattern = self.value(&command.pattern, Stands::default()).term;
            let args = vec![Argument::Of(first), Argument::Of(pattern)];
            let sets = command.sets.clone();
            return self.boxed_stage(at, "grok", args, BoxRows::Each, vec![plan], sets);
        };
        let of = self.value(&command.of, Stands::default());
        let mut set = Vec::new();
        for group in read.groups {
            let found = Term::call("capture", vec![of.term.again()])
                .with("pattern", read.pattern.as_str())
                .with("dialect", Dialect::Oniguruma)
                .with("case", Case::Exact)
                .with("group", group.inner.as_str())
                .with("lists", "each");
            let as_number = |found: Term, each: Term| {
                let each = Term::call("list_map", vec![found])
                    .with("as", "v")
                    .with("do", each);
                if of.one {
                    Term::call("get", vec![each, Term::constant(Constant::Int(0))])
                } else {
                    each
                }
            };
            let (term, ty) = match group.to {
                None => (found, Ty::Text),
                Some("int") => {
                    let number = Term::call("cast", vec![Term::element("v")])
                        .with("to", "int")
                        .with("fraction", "missing");
                    let each = Term::choose(vec![(in_32_bits(&number), number)], None);
                    (as_number(found, each), Ty::Int)
                }
                // Of 32 bits, which a module has no number for.
                Some(_) => {
                    let each =
                        Term::boxed(pure("to a number of 32 bits", vec![Term::element("v")]));
                    (as_number(found, each), Ty::Double)
                }
            };
            let term = if of.one { term } else { stats_list(term, ty) };
            let column = Column::made(&group.column, ty, of.one);
            self.env.columns.insert(group.column.clone(), column);
            set.push((stored(&group.column), term));
        }
        plan.map(set)
    }

    // unproved(pending #5242)
    fn fork(&mut self, plan: Plan, of: &[Pipeline], pipe: &mut Pipe) -> Plan {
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
    fn lookup(&mut self, plan: Plan, at: ByteSpan, join: &Join, rest: &[Step]) -> Plan {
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

/// The patterns of names as a module writes them.
// unproved(pending #5242)
fn like(patterns: &[Vec<String>]) -> Vec<String> {
    let mut like: Vec<String> = patterns.iter().map(|p| stored(&p.join("*"))).collect();
    like.sort_unstable();
    like.dedup();
    like
}

// unproved(pending #5242)
fn names_of(of: &[String]) -> crate::form::Json {
    crate::form::list(of.iter().map(|n| crate::form::text(n)).collect())
}

fn plan_is_at(plan: &Plan) -> bool {
    under(plan.draft(), "at").is_some()
}

fn stats_list(of: Term, ty: Ty) -> Term {
    expr::some_of_it(of, ty).term
}

#[cfg(test)]
mod tests {
    use super::expr::ecs_ty;
    use super::value::{Ty, address, number};
    use super::{Lowers, profile};
    use crate::form::Constant;
    use crate::told::filled::{is_tidy, is_tidy_test};

    /// What the proof takes of the profile's data (`fits::rows_hold`).
    #[test]
    fn each_row_that_is_a_term_or_a_test_is_tidy_and_takes_nothing() {
        for (of, name, row) in profile().rows() {
            let tidy = match &row.lowers {
                Lowers::Term(template) => is_tidy(template),
                Lowers::Test(template) => is_tidy_test(template),
                _ => continue,
            };
            assert!(tidy, "{of} {name}");
            assert!(row.takes.is_empty() && row.absent.is_none(), "{of} {name}");
        }
        for operator in ["neg", "mod"] {
            let written = profile()
                .rows()
                .any(|(of, name, _)| of == "operator" && name == operator);
            assert!(written, "operator {operator}");
        }
    }

    /// What `value::address` is taken to give of a text (`address_of`).
    #[test]
    fn an_address_is_the_one_elasticsearch_holds() {
        assert_eq!(address("10.0.0.1").as_deref(), Some("10.0.0.1"));
        assert_eq!(address("2001:DB8::1").as_deref(), Some("2001:DB8::1"));
        assert_eq!(address("::ffff:1.2.3.4").as_deref(), Some("1.2.3.4"));
        assert_eq!(address("10.0.0.0/8"), None);
        assert_eq!(address("host"), None);
    }

    /// What `value::number` is taken to read.
    #[test]
    fn a_number_is_an_int_a_long_a_double_or_none() {
        assert!(matches!(number("5"), Some((Constant::Int(5), Ty::Int))));
        assert!(matches!(
            number("3000000000"),
            Some((Constant::Int(3_000_000_000), Ty::Long))
        ));
        assert!(matches!(
            number("-2147483648"),
            Some((Constant::Int(-2_147_483_648), Ty::Int))
        ));
        assert!(
            matches!(number("1.5"), Some((Constant::Real(x), Ty::Double)) if x.to_bits() == 1.5_f64.to_bits())
        );
        assert!(number("9223372036854775808").is_none());
        assert!(number("1e999").is_none());
    }

    /// What `expr::ecs_ty` is taken to say of a name.
    #[test]
    fn a_name_has_the_type_that_ecs_gives_it() {
        assert_eq!(ecs_ty("process.pid"), Ty::Long);
        assert_eq!(ecs_ty("process.name"), Ty::Text);
        assert_eq!(ecs_ty("no.such.field"), Ty::Unknown);
    }
}
