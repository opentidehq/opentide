//! `correlate()`: groups of events that match a query each and share values.
//!
//! Each query is a step of a `sequence`, whose order holds only with
//! `sequence=true`. A link is a condition of the later of its two steps, and a
//! `keep` says how many matches an event of the root query has.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees

use opentide_core::ByteSpan;
use opentide_cql::ast;
use opentide_parse::ast::AstNode;

use crate::form::{Duration, From, Keys, Limit, Op, Order, Plan, Predicate, Sequence, Step, Term};
use crate::words::{Dir, Edge, MissingKey, PickKind, Place, StepTies, Truth};

use super::args::{Arg, Call};
use super::text;
use super::{Columns, DEPTH, Event, Flow, Lowerer};

/// The most queries that are lowered.
const QUERIES: usize = 16;

/// The columns each event of a match gives beside those of `include`.
const STANDARD: [&str; 3] = ["@id", "@timestamp", "@ingesttimestamp"];

/// `field <=> Other.field`.
struct Link {
    field: String,
    other: String,
    at: ByteSpan,
}

/// A link's two ends: the step and its field, of the later step first.
type Ends = ((usize, String), (usize, String), ByteSpan);

/// One named query.
struct Query {
    name: String,
    steps: Vec<ast::Step>,
    links: Vec<Link>,
    include: Vec<String>,
    /// `include: *`.
    all: bool,
    at: ByteSpan,
}

/// What a call says.
struct Pattern {
    queries: Vec<Query>,
    links: Vec<Ends>,
    /// The fields that every event of a match shares.
    shared: Vec<String>,
    /// Whether a match has the fields of its links.
    constraints: bool,
    /// Whether some query gives all its fields.
    everything: bool,
    root: usize,
    most: Limit<u32>,
    ordered: bool,
    order: Order,
    within: Option<Limit<Duration>>,
}

impl Lowerer<'_> {
    pub(super) fn correlate(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let deep = self.depth >= DEPTH / 4 || flow.aggregated;
        match self.pattern(call, at).filter(|_| !deep) {
            Some(pattern) => self.correlated(pattern, flow, at),
            None => self.box_call(call, flow, at),
        }
    }

    /// `Name: { ... } include: [...]`.
    fn correlate_query(&self, of: &Arg) -> Option<Query> {
        let mut include = Vec::new();
        let mut all = false;
        let expr = match ast::AttributedExpr::cast(of.node.clone())? {
            ast::AttributedExpr::Expr(expr) => expr,
            ast::AttributedExpr::AttributedExpression(with) => {
                for attribute in with.expression_attributes() {
                    let name = text::text(self.query, attribute.name()?.syntax());
                    if !name.eq_ignore_ascii_case("include") {
                        return None;
                    }
                    for one in Arg::new(attribute.value()?.syntax().clone()).elements() {
                        match one.literal(self.query)? {
                            name if name == "*" => all = true,
                            name if name.contains('*') => return None,
                            name => include.push(name),
                        }
                    }
                }
                with.expression()?
            }
        };
        let ast::Expr::NamedSubquery(named) = expr else {
            return None;
        };
        let pipeline = named.query()?.pipeline()?;
        let mut steps = Vec::new();
        let mut links = Vec::new();
        for step in pipeline.steps() {
            match step {
                ast::Step::LinkConstraint(link) => links.push(Link {
                    field: text::field_name(self.query, link.left()?.syntax()),
                    other: text::field_name(self.query, link.right()?.syntax()),
                    at: text::span(link.syntax()),
                }),
                // A query only picks events and changes their fields.
                ast::Step::StatsShorthand(_) => return None,
                ast::Step::FunctionCall(ref of)
                    if Call::read(self.query, of)
                        .function
                        .is_none_or(|f| f.aggregate) =>
                {
                    return None;
                }
                step => steps.push(step),
            }
        }
        Some(Query {
            name: text::text(self.query, named.name()?.syntax()).to_owned(),
            steps,
            links,
            include,
            all,
            at: text::span(named.syntax()),
        })
    }

    /// The two ends of every link.
    fn links(queries: &[Query]) -> Option<Vec<Ends>> {
        let mut out = Vec::new();
        for (i, query) in queries.iter().enumerate() {
            for link in &query.links {
                let (other, field) = queries
                    .iter()
                    .enumerate()
                    .filter_map(|(j, q)| {
                        let field = link
                            .other
                            .strip_prefix(q.name.as_str())?
                            .strip_prefix('.')?;
                        Some((j, field))
                    })
                    .max_by_key(|(j, _)| queries.get(*j).map_or(0, |q| q.name.len()))?;
                if other == i || field.is_empty() {
                    return None;
                }
                let one = (i, link.field.clone());
                let two = (other, field.to_owned());
                out.push(if i > other {
                    (one, two, link.at)
                } else {
                    (two, one, link.at)
                });
            }
        }
        Some(out)
    }

    /// What orders the events of a match; `None` for an order by something
    /// other than a time.
    fn correlate_order(&self, call: &Call, at: ByteSpan) -> Option<Order> {
        let by = call.all("sequenceBy");
        let mut names = by.iter().map(|a| a.literal(self.query));
        let time = match names.next() {
            None => "$time",
            Some(first) => match first?.as_str() {
                "@timestamp" => "$time",
                "@ingesttimestamp" => "$arrived",
                _ => return None,
            },
        };
        // The nanoseconds are in the time.
        if !names.all(|n| n.is_some_and(|n| n.ends_with("timestamp.nanos"))) {
            return None;
        }
        let key = |name: &str| {
            let term = self.at(Term::field(name, None), at);
            (term, Dir::Asc.into(), Place::Last.into())
        };
        // The identity is the last to tell two events apart.
        Some(Order(vec![key(time), key("$id")]))
    }

    /// The call, when it is one that is lowered.
    fn pattern(&self, call: &Call, at: ByteSpan) -> Option<Pattern> {
        let known = [
            "query",
            "globalConstraints",
            "includeConstraintValues",
            "includeMatchesOnceOnly",
            // How much work is spent on a set of events too large to hold.
            "iterationLimit",
            "maxPerRoot",
            "root",
            "sequence",
            "sequenceBy",
            "within",
        ];
        let twice = |name: &str| call.args.iter().filter(|(n, _)| n == name).count() > 1;
        if call.stray
            || call
                .args
                .iter()
                .any(|(n, _)| !known.contains(&n.as_str()) || (n != "query" && twice(n)))
        {
            return None;
        }
        let queries: Vec<Query> = call
            .all("query")
            .iter()
            .map(|q| self.correlate_query(q))
            .collect::<Option<_>>()?;
        let shared: Vec<String> = call
            .all("globalConstraints")
            .iter()
            .map(|a| a.literal(self.query))
            .collect::<Option<_>>()?;
        let ordered = call.flag(self.query, "sequence", false)?;
        let constraints = call.flag(self.query, "includeConstraintValues", true)?;
        let alike = |(i, q): (usize, &Query)| queries.iter().skip(i + 1).any(|p| p.name == q.name);
        if !(2..=QUERIES).contains(&queries.len())
            || call.flag(self.query, "includeMatchesOnceOnly", false)?
            || queries.iter().enumerate().any(alike)
            || (!ordered && call.get("sequenceBy").is_some())
        {
            return None;
        }
        let root = match call.get("root") {
            None => 0,
            Some(root) => {
                let root = root.literal(self.query)?;
                queries.iter().position(|q| q.name == root)?
            }
        };
        let most = match call.get("maxPerRoot") {
            None => Limit::by(From::Default, 1),
            Some(most) => Limit::stated(most.literal(self.query)?.parse().ok()?),
        };
        let within = match call.get("within") {
            None => None,
            Some(within) => {
                let seconds = text::seconds(&within.literal(self.query)?)?;
                Some(Limit::stated(Duration::seconds(seconds)))
            }
        };
        Some(Pattern {
            links: Self::links(&queries)?,
            order: self.correlate_order(call, at)?,
            everything: queries.iter().any(|q| q.all),
            queries,
            shared,
            constraints,
            root,
            most,
            ordered,
            within,
        })
    }

    fn correlated(&mut self, of: Pattern, flow: &mut Flow, at: ByteSpan) {
        // The rows each query reads are those of the stages before.
        let source = if self.only_source(flow) {
            flow.plan.again()
        } else {
            let name = self.name("events");
            let input = std::mem::replace(&mut flow.plan, Plan::named(""));
            self.s.plan(&name, input, true)
        };
        let mut steps = Vec::new();
        let mut columns = Vec::new();
        for (i, query) in of.queries.iter().enumerate() {
            let mut own = Flow::new(self.at(source.again(), query.at));
            own.cols = flow.cols.clone();
            self.depth += 1;
            self.stages(&query.steps, &mut own);
            self.depth -= 1;
            let (step, names) = self.correlate_step(&of, query, i, own);
            steps.push(step);
            columns.extend(names.into_iter().map(|n| format!("{}.{n}", query.name)));
        }
        let Pattern {
            queries,
            shared,
            everything,
            root,
            most,
            ordered,
            order,
            within,
            ..
        } = of;
        let of = Sequence {
            order,
            ties: StepTies::Pick.into(),
            within: within.map(|w| (w, Edge::Stays.into())),
            pick: PickKind::Every.into(),
            missing_key: (!shared.is_empty()).then(|| MissingKey::Drop.into()),
        };
        self.node(flow, at, |_| {
            let plan = Plan::sequence(steps, of);
            if ordered {
                plan
            } else {
                plan.with("in_order", false)
            }
        });
        self.first_matches(flow, at, &queries, root, (most, ordered));
        self.matches_columns(flow, at, &queries, &columns, (root, ordered, everything));
    }

    /// The rows of one query with the columns the match gives and reads, and
    /// the names of those it gives.
    fn correlate_step(
        &mut self,
        of: &Pattern,
        query: &Query,
        i: usize,
        mut own: Flow,
    ) -> (Step, Vec<String>) {
        let mut names: Vec<String> = STANDARD.iter().map(|n| (*n).to_owned()).collect();
        let linked = of.links.iter().flat_map(|(one, two, _)| [one, two]);
        let mut add = |name: &String| {
            if !names.contains(name) {
                names.push(name.clone());
            }
        };
        query.include.iter().for_each(&mut add);
        if of.constraints {
            linked.filter(|(j, _)| *j == i).for_each(|(_, f)| add(f));
            of.shared.iter().for_each(add);
        }
        let mut set: Vec<(String, Term)> = names
            .iter()
            .map(|n| (n.clone(), self.read(n, &own.cols, query.at).0))
            .collect();
        let mut tests = Vec::new();
        for (l, (later, earlier, at)) in of.links.iter().enumerate() {
            let column = format!("$link{l}");
            for (j, field) in [later, earlier] {
                if *j == i {
                    set.push((column.clone(), self.read(field, &own.cols, *at).0));
                }
            }
            if later.0 == i {
                let other = of.queries.get(earlier.0).map_or("", |q| q.name.as_str());
                tests.push((column, other, *at));
            }
        }
        let mut by = Vec::new();
        for (k, field) in of.shared.iter().enumerate() {
            let column = format!("$key{k}");
            set.push((column.clone(), self.read(field, &own.cols, query.at).0));
            by.push(self.at(Term::field(&column, None), query.at));
        }
        let events = super::transform::EVENT.map(str::to_owned).to_vec();
        self.node(&mut own, query.at, |plan| {
            if of.everything {
                plan.map(set)
            } else {
                plan.project(set, events)
            }
        });
        let step = Step::new(&query.name, own.plan, by);
        (self.linked(step, tests), names)
    }

    /// A step whose links to those before it are its condition.
    fn linked(&self, step: Step, tests: Vec<(String, &str, ByteSpan)>) -> Step {
        let mut all: Vec<Predicate> = tests
            .into_iter()
            .map(|(column, step, at)| {
                let own = self.at(Term::field(&column, None), at);
                let other = self.at(Term::field(&column, Some(step)), at);
                self.at(
                    Predicate::test(own, Op::Eq(None), vec![other], Truth::False),
                    at,
                )
            })
            .collect();
        match all.len() {
            0 => step,
            1 => step.only(all.remove(0)),
            _ => step.only(Predicate::all(all)),
        }
    }

    /// The first matches of each event of the root query. With an order they
    /// are the earliest by each step in turn; without one no page says.
    fn first_matches(
        &mut self,
        flow: &mut Flow,
        at: ByteSpan,
        queries: &[Query],
        root: usize,
        (most, ordered): (Limit<u32>, bool),
    ) {
        let name = queries.get(root).map_or("", |q| q.name.as_str());
        let key = self.at(Term::field(&format!("${name}.id"), None), at);
        let order = if ordered {
            let keys = queries.iter().flat_map(|q| ["time", "id"].map(|k| (q, k)));
            Order(
                keys.map(|(q, k)| {
                    let term = self.at(Term::field(&format!("${}.{k}", q.name), None), at);
                    (term, Dir::Asc.into(), Place::Last.into())
                })
                .collect(),
            )
        } else {
            Order::default()
        };
        self.node(flow, at, |plan| {
            plan.keep(most, Keys::by(vec![key], MissingKey::Same), order)
        });
    }

    /// The columns of a match: `Name.field`, and `@timestamp`, which is that
    /// of the first event in every sample the vendor shows.
    fn matches_columns(
        &mut self,
        flow: &mut Flow,
        at: ByteSpan,
        queries: &[Query],
        columns: &[String],
        (root, ordered, everything): (usize, bool, bool),
    ) {
        let millis = |of: &Self, column: &str| {
            let time = of.at(Term::field(column, None), at);
            let millis = Term::call("cast", vec![time])
                .with("to", "int")
                .with("unit", "1ms");
            of.at(millis, at)
        };
        let first = millis(self, "first");
        let time = if ordered && root == 0 {
            first
        } else {
            let name = queries.get(root).map_or("", |q| q.name.as_str());
            let of_root = millis(self, &format!("${name}.time"));
            let unknown = self.profile.unknown("correlate_time");
            self.at(Term::open(&unknown, first, of_root), at)
        };
        let mut set = vec![("@timestamp".to_owned(), time)];
        for name in ["@id", "@ingesttimestamp"] {
            if self.query.contains(name) {
                let any = self.at(Term::any(&self.profile.unknown("correlate_event")), at);
                set.push((name.to_owned(), any));
            }
        }
        self.closes(&flow.cols);
        if everything {
            self.everything(&flow.cols);
        }
        flow.cols = Columns {
            changed: true,
            no_time: true,
            event: Event::Lost,
            ..Columns::default()
        };
        for (name, _) in &set {
            flow.cols.set(name, name != "@id");
        }
        for name in columns {
            flow.cols.set(name, name.ends_with("timestamp"));
        }
        let keep = columns.to_vec();
        self.node(flow, at, |plan| {
            if everything {
                plan.map(set).with(
                    "drop",
                    crate::form::list(vec![crate::form::text("first"), crate::form::text("last")]),
                )
            } else {
                plan.project(set, keep)
            }
        });
        flow.aggregated = true;
    }
}
