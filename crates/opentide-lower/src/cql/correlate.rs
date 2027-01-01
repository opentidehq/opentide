//! `correlate()`: groups of events that match a query each and share values.
//!
//! Each query is a step of a `sequence`, whose order holds only with
//! `sequence=true`. A link is a condition of the later of its two steps, and a
//! `keep` says how many matches an event of the root query has.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;
use opentide_cql::reading::{self, Arg, Call, Given, Kind, Stage};

use crate::form::{Duration, From, Keys, Limit, Op, Order, Plan, Predicate, Sequence, Step, Term};
use crate::words::{Dir, Edge, MissingKey, PickKind, Place, StepTies, Truth};

mod aggregation;

use super::join::has_dollar;
use super::text;
use super::{Columns, DEPTH, Event, Flow, Lowerer, Written};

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
    steps: Vec<reading::Step>,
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
    /// How many matches one event of the root may have, also as a limit.
    per_root: u32,
    most: Limit<u32>,
    ordered: bool,
    order: Order,
    within: Option<Limit<Duration>>,
    /// What it asks beside the sequence.
    more: aggregation::More,
}

/// Whether a saved search only picks events and changes their fields, as a
/// query of `correlate()` does: it has no link and no aggregate function.
fn picks_only(written: Written<'_>, at: usize) -> bool {
    let Some((one, inner)) = written.called(at) else {
        return false;
    };
    one.steps.iter().all(|step| match &step.is {
        Stage::Stats(_) | Stage::Link(..) => false,
        Stage::Call(of) => of.function().is_some_and(|f| !f.aggregate),
        Stage::Saved => picks_only(inner, step.at.start),
        _ => true,
    })
}

impl Lowerer<'_> {
    pub(super) fn correlate(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let deep = self.depth >= DEPTH / 4 || flow.aggregated;
        match self.pattern(call, &flow.cols, at).filter(|_| !deep) {
            Some(pattern) if self.aggregates(&pattern) => self.correlated(pattern, flow, at),
            _ => self.box_call(call, flow, at),
        }
    }

    /// `Name: { ... } include: [...]`.
    fn correlate_query(&self, of: &Arg) -> Option<Query> {
        let mut include = Vec::new();
        let mut all = false;
        let expr = match &of.is {
            Given::Expr(expr) => expr,
            Given::With(expr, attributes) => {
                for (name, value) in attributes {
                    if !name.eq_ignore_ascii_case("include") {
                        return None;
                    }
                    for one in Arg::of(value.clone()).elements() {
                        match one.literal()? {
                            name if name == "*" => all = true,
                            name if name.contains('*') => return None,
                            name => include.push(name),
                        }
                    }
                }
                expr
            }
            Given::Word(..) | Given::Assign(_) => return None,
        };
        let Kind::Named(name, Some(pipeline)) = &expr.is else {
            return None;
        };
        let mut steps = Vec::new();
        let mut links = Vec::new();
        for step in &pipeline.steps {
            match &step.is {
                Stage::Link(field, other) => links.push(Link {
                    field: field.clone(),
                    other: other.clone(),
                    at: step.at,
                }),
                // A saved search can hold a link, which is not read here.
                Stage::Saved if !picks_only(self.as_written(), step.at.start) => return None,
                // A query only picks events and changes their fields.
                Stage::Stats(_) => return None,
                Stage::Call(of) if of.function().is_none_or(|f| f.aggregate) => {
                    return None;
                }
                _ => steps.push(step.clone()),
            }
        }
        Some(Query {
            name: name.clone(),
            steps,
            links,
            include,
            all,
            at: expr.at,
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
        let mut names = by.iter().map(|a| a.literal());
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
    fn pattern(&mut self, call: &Call, cols: &Columns, at: ByteSpan) -> Option<Pattern> {
        let known = [
            "aggregation",
            "query",
            "globalConstraints",
            "includeConstraintValues",
            "includeMatchesOnceOnly",
            // How much work is spent on a set of events too large to hold.
            "iterationLimit",
            "jitterTolerance",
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
        // An argument that names a field of another query is a link too.
        let names: Vec<String> = queries.iter().map(|q| format!("{}.", q.name)).collect();
        let refers = |step: &reading::Step| {
            let Stage::Saved = step.is else {
                return false;
            };
            let given = self.saved.given.get(&self.stage_key(step.at));
            given
                .into_iter()
                .flatten()
                .any(|value| names.iter().any(|n| value.starts_with(n.as_str())))
        };
        if queries.iter().any(|q| q.steps.iter().any(refers)) {
            return None;
        }
        let shared: Vec<String> = call
            .all("globalConstraints")
            .iter()
            .map(|a| a.literal())
            .collect::<Option<_>>()?;
        let ordered = call.flag("sequence", false)?;
        let constraints = call.flag("includeConstraintValues", true)?;
        let alike = |(i, q): (usize, &Query)| queries.iter().skip(i + 1).any(|p| p.name == q.name);
        if !(2..=QUERIES).contains(&queries.len())
            || queries.iter().enumerate().any(alike)
            || (!ordered && call.get("sequenceBy").is_some())
        {
            return None;
        }
        let root = match call.get("root") {
            None => 0,
            Some(root) => {
                let root = root.literal()?;
                queries.iter().position(|q| q.name == root)?
            }
        };
        let (per_root, most) = match call.get("maxPerRoot") {
            None => (1, Limit::by(From::Default, 1)),
            Some(most) => {
                let most: u32 = most.literal()?.parse().ok()?;
                (most, Limit::stated(most))
            }
        };
        let seconds = match call.get("within") {
            None => None,
            Some(within) => Some(text::seconds(&within.literal()?)?),
        };
        let within = seconds.map(|s| Limit::stated(Duration::seconds(s)));
        let more = self.more(call, cols, &queries, (ordered, seconds))?;
        let links = Self::links(&queries)?;
        // The columns of a match are named after the fields they have.
        let linked = has_dollar(links.iter().flat_map(|(one, two, _)| [&one.1, &two.1]));
        if has_dollar(queries.iter().flat_map(|q| &q.include))
            || (constraints && (linked || has_dollar(shared.iter())))
        {
            return None;
        }
        Some(Pattern {
            more,
            links,
            order: self.correlate_order(call, at)?,
            everything: queries.iter().any(|q| q.all),
            queries,
            shared,
            constraints,
            root,
            per_root,
            most,
            ordered,
            within,
        })
    }

    fn correlated(&mut self, mut of: Pattern, flow: &mut Flow, at: ByteSpan) {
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
        let sequence = Sequence {
            order: std::mem::take(&mut of.order),
            ties: StepTies::Pick.into(),
            within: of.within.take().map(|w| (w, Edge::Stays.into())),
            pick: PickKind::Every.into(),
            missing_key: (!of.shared.is_empty()).then(|| MissingKey::Drop.into()),
        };
        let in_order = of.ordered && of.more.jitter.is_none();
        self.node(flow, at, |_| {
            let plan = Plan::sequence(steps, sequence);
            if in_order {
                plan
            } else {
                plan.with("in_order", false)
            }
        });
        let (root, ordered) = (of.root, of.ordered);
        if of.more.once {
            self.matches_once(flow, at, &of.queries, (root, of.per_root), ordered);
        } else {
            let most = std::mem::replace(&mut of.most, Limit::by(From::Default, 1));
            self.first_matches(flow, at, &of.queries, root, (most, ordered));
        }
        let added = if of.more.aggregations.is_empty() {
            Vec::new()
        } else {
            // `aggregates` found that all of them are lowered.
            self.aggregated(&of, &source, flow, at).unwrap_or_default()
        };
        let everything = of.everything;
        self.matches_columns(
            flow,
            at,
            &of.queries,
            (&columns, &added),
            (root, ordered, everything),
        );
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
        let mut aggregated: Vec<(String, Term)> = Vec::new();
        for (a, aggregation) in of.more.aggregations.iter().enumerate() {
            let ends = aggregation.ends.iter().zip(&aggregation.links);
            for (l, ((j, field), link)) in ends.enumerate() {
                if *j == i {
                    let column = aggregation::linked_column(a, l);
                    let value = self.text_key(field, &own.cols, link.at);
                    aggregated.push((column, value));
                }
            }
        }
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
                    set.push((column.clone(), self.text_key(field, &own.cols, *at)));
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
            set.push((column.clone(), self.text_key(field, &own.cols, query.at)));
            by.push(self.at(Term::field(&column, None), query.at));
        }
        set.extend(aggregated);
        let events = super::transform::EVENT.map(str::to_owned).to_vec();
        self.node(&mut own, query.at, |plan| {
            if of.everything {
                plan.map(set)
            } else {
                plan.project(set, events)
            }
        });
        let step = Step::new(&query.name, own.plan, by);
        let jitter = of
            .more
            .jitter
            .and_then(|seconds| self.jitter(of, i, seconds, query.at));
        (self.linked(step, tests, jitter), names)
    }

    /// A step whose links to those before it are its condition.
    fn linked(
        &self,
        step: Step,
        tests: Vec<(String, &str, ByteSpan)>,
        jitter: Option<Predicate>,
    ) -> Step {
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
        all.extend(jitter);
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
        let order = self.matches_order(queries, ordered, at);
        self.node(flow, at, |plan| {
            plan.keep(most, Keys::by(vec![key], MissingKey::Same), order)
        });
    }

    /// The order of the matches: that of their events, where the queries have
    /// one.
    fn matches_order(&self, queries: &[Query], ordered: bool, at: ByteSpan) -> Order {
        if !ordered {
            return Order::default();
        }
        let keys = queries.iter().flat_map(|q| ["time", "id"].map(|k| (q, k)));
        Order(
            keys.map(|(q, k)| {
                let term = self.at(Term::field(&format!("${}.{k}", q.name), None), at);
                (term, Dir::Asc.into(), Place::Last.into())
            })
            .collect(),
        )
    }

    /// The columns of a match: `Name.field`, and `@timestamp`, which is that
    /// of the first event in every sample the vendor shows.
    fn matches_columns(
        &mut self,
        flow: &mut Flow,
        at: ByteSpan,
        queries: &[Query],
        (columns, added): (&[String], &[(String, bool)]),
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
            if self.mentions(name) {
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
        let mut keep = columns.to_vec();
        for (name, number) in added {
            flow.cols.set(name, *number);
            keep.push(name.clone());
        }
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
