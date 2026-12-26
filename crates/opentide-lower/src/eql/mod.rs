//! EQL (#4520): an event query, a sequence or a sample, and its pipes. Its
//! profile is `data/catalogs/eql/mir/`.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees; `crate::seal` checks what
//! comes out

mod condition;
pub(crate) mod value;

use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_eql::reading::{field, span, string_value};
use opentide_eql::{SyntaxKind as K, SyntaxNode};

use self::condition::{Lower, Settled, bare, chain, connectives, fields_in, has, inside, settled};
use crate::esql::value::{DAY, stored};
use crate::form::{
    Agg, Aggregate, Argument, Boxed, Choice, Constant, Duration, Frame, Keys, Limit, Op, Order,
    Plan, Predicate, Sequence, Step, Term, Why, int, object,
};
use crate::profile::Profile;
use crate::session::{Lowered, Refused, Session};
use crate::words::{
    BoxRows, Dir, Edge, Edges, ListKey, MissingKey, PickKind, Place, StepTies, Truth,
};

/// What EQL means.
static PROFILE: LazyLock<Profile> = LazyLock::new(|| {
    Profile::read(&[
        opentide_dataset::text!("data/catalogs/eql/mir/answers.toml"),
        opentide_dataset::text!("data/catalogs/eql/mir/functions.toml"),
    ])
    .unwrap_or_else(|wrong| unreachable!("a test reads the profile: {wrong}"))
});

/// The profile of the language.
#[must_use]
pub fn profile() -> &'static Profile {
    &PROFILE
}

/// What is known of a query beside its text: what a request of it says.
#[derive(Debug, Clone, Copy, Default)]
pub struct Context<'c> {
    /// The indices it reads; `events` when nobody says.
    pub indices: &'c [&'c str],
    /// The field of the event category; `event.category` when left out.
    pub category: Option<&'c str>,
    /// The field that orders events; `@timestamp` when left out.
    pub timestamp: Option<&'c str>,
    /// The field that orders events of one time.
    pub tiebreaker: Option<&'c str>,
}

/// An EQL query as a module.
///
/// # Errors
///
/// When it does not parse, or is no query.
pub fn lower(source: &str, context: Context<'_>) -> Result<Lowered, Refused> {
    let parsed = opentide_eql::parser::parse(source);
    if let Some(error) = parsed.errors.first() {
        return Err(Refused::Syntax(
            Some(ByteSpan::new(
                usize::from(error.gap.start()),
                usize::from(error.gap.end()),
            )),
            error.message.clone(),
        ));
    }
    let root = SyntaxNode::new_root(parsed.green);
    let Some(query) = root.children().find(|n| n.kind() != K::PIPE_STAGE) else {
        return Err(Refused::Empty);
    };
    if source.len() > i32::MAX as usize {
        return Err(Refused::Long);
    }
    let mut s = Session::new(profile(), source);
    connectives(&mut s, &root);
    let stages = [
        K::EVENT_QUERY,
        K::SEQUENCE,
        K::SAMPLE,
        K::JOIN,
        K::PIPE_STAGE,
    ];
    for node in root.children().filter(|n| stages.contains(&n.kind())) {
        s.stage(span(&node));
    }
    if matches!(query.kind(), K::SEQUENCE | K::SAMPLE) {
        for term in inside(&query) {
            if matches!(term.kind(), K::SEQUENCE_TERM | K::JOIN_TERM) {
                s.stage(span(&term));
            }
        }
    }
    let ecs = !context.indices.is_empty() && opentide_ecs::indices_are_ecs(context.indices);
    if !context.indices.is_empty() {
        s.used("index".to_owned());
    }
    for (name, given) in [
        ("event_category_override", context.category),
        ("timestamp_field", context.timestamp),
        ("tiebreaker_field", context.tiebreaker),
    ] {
        if given.is_some() {
            s.used(name.to_owned());
        }
    }
    let mut work = Query {
        lower: Lower::new(s, source, ecs),
        context,
    };
    let plan = match query.kind() {
        K::EVENT_QUERY => {
            let plan = work.events(&query);
            work.placed(plan, &query)
        }
        K::SEQUENCE => work.sequence(&query),
        K::SAMPLE => work.sample(&query),
        _ => {
            let of = Boxed::new(
                "join",
                Why::Unsupported,
                vec![Argument::Of(Term::text(
                    source.get(range(&query)).unwrap_or_default(),
                ))],
            );
            let plan = Plan::boxed(of, vec![work.source()], BoxRows::Any);
            work.placed(plan, &query)
        }
    };
    let pipes: Vec<_> = root
        .children()
        .filter(|n| n.kind() == K::PIPE_STAGE)
        .collect();
    let of = match query.kind() {
        K::EVENT_QUERY => match asks(&query, source) {
            Settled::Is(true) => Rows::Everything,
            Settled::Unsure => Rows::Unsure,
            _ => Rows::Events,
        },
        _ => Rows::Sequences,
    };
    let plan = work.pipes(plan, of, &pipes);
    work.lower.s.finish_boxing(plan)
}

fn range(node: &SyntaxNode) -> std::ops::Range<usize> {
    let of = span(node);
    of.start..of.end
}

/// What a pipe reads.
#[derive(Clone, Copy, PartialEq)]
enum Rows {
    Sequences,
    Events,
    /// The events of a query that asks for no category and nothing else.
    Everything,
    /// The events of one of which it isn't said whether it does.
    Unsure,
}

/// Whether an event query asks for anything: `any where true` does not.
fn asks(query: &SyntaxNode, source: &str) -> Settled {
    let parts = inside(query);
    if parts.first().is_none_or(|n| n.kind() != K::ANY) {
        return Settled::No;
    }
    parts
        .get(1)
        .map_or(Settled::Is(true), |n| settled(n, source))
}

/// One query at work.
struct Query<'q, 'c> {
    lower: Lower<'q>,
    context: Context<'c>,
}

/// A condition of a step that reads nothing but one of its keys.
struct KeyAsked {
    step: usize,
    place: usize,
    name: String,
    part: SyntaxNode,
}

/// The keys of a sequence or a sample.
struct By {
    /// What they are.
    terms: Vec<Term>,
    /// Those an event has to have.
    needed: Vec<Term>,
    /// The field of each.
    names: Vec<Option<String>>,
}

impl Query<'_, '_> {
    fn placed(&self, plan: Plan, node: &SyntaxNode) -> Plan {
        plan.at(self.lower.s.place(span(node)), self.lower.s.via())
    }

    fn source(&self) -> Plan {
        let names: Vec<String> = match self.context.indices {
            [] => vec!["events".to_owned()],
            some => some.iter().map(|&name| name.to_owned()).collect(),
        };
        Plan::source(&names)
    }

    /// `category where condition`, in a query or in brackets.
    fn events(&mut self, node: &SyntaxNode) -> Plan {
        let mut plan = self.source();
        let parts = inside(node);
        let mut parts = parts
            .iter()
            .filter(|n| n.kind() != K::MISSING_EVENT_OPEN)
            .peekable();
        if let Some(of) = parts.next_if(|n| matches!(n.kind(), K::ANY | K::EVENT_CATEGORY))
            && of.kind() == K::EVENT_CATEGORY
        {
            let raw = self.lower.text(of);
            let name = string_value(raw).unwrap_or_else(|| raw.to_owned());
            let field = self.context.category.unwrap_or("event.category");
            let is = Predicate::test(
                Term::field(&stored(field), None),
                Op::Eq(None),
                vec![Term::text(&name)],
                Truth::False,
            );
            let is = is.at(self.lower.s.place(span(of)), self.lower.s.via());
            plan = plan.filter(is);
        }
        match parts.next() {
            Some(condition) => {
                let holds = self.lower.filter(condition);
                plan.filter(holds)
            }
            None => plan,
        }
    }

    /// Whether a row is of another time than those of some steps.
    fn at_other_times(&self, steps: &[Option<usize>]) -> Predicate {
        let time = self.time();
        let each = steps.iter().flatten().map(|n| {
            let other = Term::field(&time, Some(&(n + 1).to_string()));
            let own = Term::field(&time, None);
            let same = Predicate::test(own, Op::Eq(None), vec![other], Truth::False);
            Predicate::not(same)
        });
        Predicate::all(each.collect())
    }

    /// The column of the time.
    fn time(&self) -> String {
        match self.context.timestamp {
            None | Some("@timestamp") => "$time".to_owned(),
            Some(other) => stored(other),
        }
    }

    /// The order of the events: their time, and the field that breaks ties. One
    /// without a value is before the others.
    fn order(&self) -> Order {
        let mut keys = vec![(
            Term::field(&self.time(), None),
            Dir::Asc.into(),
            Place::First.into(),
        )];
        if let Some(name) = self.context.tiebreaker {
            let by = Term::field(&stored(name), None);
            keys.push((by, Dir::Asc.into(), Place::First.into()));
        }
        Order(keys)
    }

    /// The keys that `by` names, those of the whole query first.
    fn keys(&self, nodes: &[Option<SyntaxNode>]) -> By {
        let mut by = By {
            terms: Vec::new(),
            needed: Vec::new(),
            names: Vec::new(),
        };
        for key in nodes.iter().flatten().flat_map(inside) {
            let term = match field(&key, self.lower.source) {
                Some((name, optional)) if key.kind() == K::FIELD => {
                    let term = self.lower.column(&name);
                    if !optional {
                        by.needed.push(term.again());
                    }
                    by.names.push(Some(name));
                    term
                }
                // Elasticsearch takes only fields.
                _ => {
                    by.names.push(None);
                    Term::boxed(Boxed::new(
                        "by",
                        Why::Unsupported,
                        vec![Argument::Of(Term::text(self.lower.text(&key)))],
                    ))
                }
            };
            by.terms.push(term.at(span(&key), &[]));
        }
        by
    }

    /// Whether a key of the query may be missing (`?user.id`).
    fn optional(&self, query: &SyntaxNode) -> bool {
        query
            .descendants()
            .filter(|n| n.kind() == K::JOIN_KEYS)
            .flat_map(|n| inside(&n))
            .any(|key| field(&key, self.lower.source).is_some_and(|(_, optional)| optional))
    }

    /// The events of a step, with the keys the query says each has.
    fn step(&mut self, term: &SyntaxNode, by: &By, optional: bool, timed: bool) -> Plan {
        let events = inside(term).into_iter().find(|n| n.kind() == K::SUBQUERY);
        let plan = match events {
            Some(events) => self.events(&events),
            None => self.source(),
        };
        let plan = match self.context.timestamp {
            // Only a sequence needs the time of its events.
            Some(name) if timed && name != "@timestamp" => {
                plan.filter(Predicate::present(self.lower.column(name)))
            }
            _ => plan,
        };
        if !optional || by.needed.is_empty() {
            return plan;
        }
        let have = by.needed.iter().map(|key| Predicate::present(key.again()));
        plan.filter(Predicate::all(have.collect()))
    }

    /// What the steps ask of nothing but a key. Elasticsearch asks each of every
    /// step, which matters where an event has several values of the key.
    fn of_keys(&self, terms: &[SyntaxNode], keys: &[By]) -> Vec<KeyAsked> {
        let mut all = Vec::new();
        for (step, (term, by)) in terms.iter().zip(keys).enumerate() {
            let events = inside(term).into_iter().find(|n| n.kind() == K::SUBQUERY);
            let parts = events.map(|n| inside(&n)).unwrap_or_default();
            let kinds = [K::ANY, K::EVENT_CATEGORY, K::MISSING_EVENT_OPEN];
            let Some(condition) = parts.into_iter().find(|n| !kinds.contains(&n.kind())) else {
                continue;
            };
            let condition = bare(&condition);
            let parts = if condition.kind() == K::AND_EXPRESSION {
                chain(&condition, K::AND_EXPRESSION)
            } else {
                vec![condition]
            };
            for part in parts {
                let fields = fields_in(&part, self.lower.source);
                let [(name, _)] = fields.as_slice() else {
                    continue;
                };
                let place = by.names.iter().position(|n| n.as_ref() == Some(name));
                all.extend(place.map(|place| KeyAsked {
                    step,
                    place,
                    name: name.clone(),
                    part,
                }));
            }
        }
        all
    }

    /// The events of a step that meet what the others ask of their keys.
    fn with_keys(&mut self, mut plan: Plan, step: usize, by: &By, asked: &[KeyAsked]) -> Plan {
        let mut done = Vec::new();
        for of in asked {
            if let Some(Some(own)) = by.names.get(of.place) {
                let says = (self.lower.text(&of.part), of.place);
                let known = done.contains(&says);
                done.push(says);
                let mine = |one: &KeyAsked| {
                    one.step == step && (self.lower.text(&one.part), one.place) == says
                };
                if of.step == step || known || asked.iter().any(mine) {
                    continue;
                }
                self.lower.renamed = Some((of.name.clone(), own.clone()));
                plan = plan.filter(self.lower.filter(&of.part));
                self.lower.renamed = None;
            }
        }
        plan
    }

    /// The keys of a step: those of its sequence, then its own.
    fn keys_of(&self, term: &SyntaxNode, shared: Option<&SyntaxNode>) -> By {
        let own = inside(term).into_iter().find(|n| n.kind() == K::JOIN_KEYS);
        self.keys(&[shared.cloned(), own])
    }

    /// A sequence that is not lowered, whole: one that only both ends rule out, or
    /// one whose steps have keys that do not pair up, which Elasticsearch refuses.
    fn unread_sequence(&mut self, node: &SyntaxNode) -> Plan {
        let of = Argument::Of(Term::text(self.lower.text(node)));
        let of = Boxed::new("sequence", Why::Unsupported, vec![of]);
        let plan = Plan::boxed(of, vec![self.source()], BoxRows::Any);
        self.placed(plan, node)
    }

    fn sequence(&mut self, node: &SyntaxNode) -> Plan {
        let parts = inside(node);
        let shared = parts.iter().find(|n| n.kind() == K::JOIN_KEYS).cloned();
        let span_of = parts.iter().find(|n| n.kind() == K::SEQUENCE_PARAMS);
        let optional = self.optional(node);
        let mut terms: Vec<_> = parts
            .iter()
            .filter(|n| n.kind() == K::SEQUENCE_TERM)
            .cloned()
            .collect();
        let until = has(node, K::UNTIL_KW).then(|| terms.pop()).flatten();
        if let ([first, .., last], true) = (terms.as_slice(), terms.len() > 1)
            && missing(first)
            && missing(last)
        {
            // Only both events together rule such a sequence out, which no
            // forbidden step says.
            return self.unread_sequence(node);
        }
        let keys: Vec<By> = terms
            .iter()
            .map(|term| self.keys_of(term, shared.as_ref()))
            .collect();
        let last = until
            .as_ref()
            .map(|term| self.keys_of(term, shared.as_ref()));
        if !pair_up(keys.iter().chain(&last)) {
            return self.unread_sequence(node);
        }
        let of_keys = self.of_keys(&terms, &keys);
        let mut steps = Vec::new();
        let mut keyed = false;
        for (n, (term, by)) in terms.iter().zip(keys).enumerate() {
            keyed |= !by.terms.is_empty();
            let events = self.step(term, &by, optional, true);
            let events = self.with_keys(events, n, &by, &of_keys);
            let events = self.placed(events, term);
            let step = Step::new(&(n + 1).to_string(), events, by.terms);
            let step = match self.runs(term) {
                Some(runs) if runs > 1 => step.with("times", int(runs)),
                _ => step,
            };
            let step = if missing(term) {
                // A missing event is looked for by time alone, so one at the time
                // of an event beside it is not between them.
                let step = step.forbidden().with("ties", StepTies::Apart);
                // The field that breaks ties does not put it between them either.
                // A step that finds nothing has no time, so these are the nearest
                // that find an event.
                let before = terms[..n].iter().rposition(|t| !missing(t));
                let after = terms[n..].iter().position(|t| !missing(t)).map(|k| n + k);
                let beside = [before, after];
                match self.context.tiebreaker {
                    Some(_) => step.only(self.at_other_times(&beside)),
                    None => step,
                }
            } else {
                step
            };
            steps.push(step);
        }
        let within = span_of.map(|params| {
            let of = inside(params);
            let length = of.iter().find(|n| n.kind() == K::TIME_UNIT);
            let length = length.and_then(|n| self.length(n));
            let within = match length {
                Some(length) => Limit::stated(Duration(length)),
                None => Limit::any(&self.lower.unknown("maxspan", None), None),
            };
            (within, Edge::Stays.into())
        });
        let last_missing = terms.last().is_some_and(missing);
        let ties = self.lower.unknown("ties", None);
        let mut plan = Plan::sequence(
            steps,
            Sequence {
                order: self.order(),
                ties: Choice::open(&ties, StepTies::Pick, StepTies::Apart),
                within,
                pick: PickKind::Pending.into(),
                missing_key: keyed.then(|| missing_key(optional)),
            },
        );
        if keyed {
            plan = plan.with("list_key", ListKey::Each);
        }
        if last_missing {
            plan = plan.with("settled", false);
        }
        if let Some(term) = until {
            let own = inside(&term).into_iter().find(|n| n.kind() == K::JOIN_KEYS);
            let by = self.keys(&[shared, own]);
            let events = self.step(&term, &by, optional, true);
            let events = self.placed(events, &term);
            let by =
                crate::form::list(by.terms.into_iter().map(crate::form::Value::json).collect());
            let edge = self.lower.unknown("until", None);
            let edges = Choice::open(&edge, Edges::Open, Edges::RightOpen);
            let until = object(vec![
                ("input", crate::form::Value::json(events)),
                ("by", by),
                ("edges", crate::form::Value::json(edges)),
            ]);
            plan = plan.with("until", until);
        }
        self.placed(plan, node)
    }

    fn sample(&mut self, node: &SyntaxNode) -> Plan {
        let parts = inside(node);
        let shared = parts.iter().find(|n| n.kind() == K::JOIN_KEYS).cloned();
        let optional = self.optional(node);
        let terms: Vec<_> = parts
            .iter()
            .filter(|n| n.kind() == K::JOIN_TERM)
            .cloned()
            .collect();
        let own = |term: &SyntaxNode| inside(term).into_iter().find(|n| n.kind() == K::JOIN_KEYS);
        let keys: Vec<By> = terms
            .iter()
            .map(|t| self.keys(&[shared.clone(), own(t)]))
            .collect();
        let of_keys = self.of_keys(&terms, &keys);
        let mut steps = Vec::new();
        let mut keyed = false;
        for (n, (term, by)) in terms.iter().zip(keys).enumerate() {
            keyed |= !by.terms.is_empty();
            let events = self.step(term, &by, optional, false);
            let events = self.with_keys(events, n, &by, &of_keys);
            let events = self.placed(events, term);
            let step = Step::new(&(n + 1).to_string(), events, by.terms);
            steps.push(step);
        }
        let plan = Plan::sequence(
            steps,
            Sequence {
                // A sample has no order: it reads events without a time too.
                order: Order(vec![(
                    Term::field("$time", None),
                    Dir::Asc.into(),
                    Place::First.into(),
                )]),
                ties: StepTies::Together.into(),
                within: None,
                pick: PickKind::One.into(),
                missing_key: keyed.then(|| missing_key(optional)),
            },
        )
        .with("in_order", false);
        let plan = if keyed {
            plan.with("list_key", ListKey::Each)
        } else {
            plan
        };
        self.placed(plan, node)
    }

    /// The number of `with runs=3`.
    fn runs(&self, term: &SyntaxNode) -> Option<i64> {
        let option = inside(term)
            .into_iter()
            .find(|n| n.kind() == K::TERM_OPTION)?;
        let number = inside(&option)
            .into_iter()
            .find(|n| n.kind() == K::NUMBER)?;
        self.lower.text(&number).parse().ok()
    }

    /// The nanoseconds of a `maxspan`.
    fn length(&self, node: &SyntaxNode) -> Option<i64> {
        let parts = inside(node);
        let part = |kind| parts.iter().find(|n| n.kind() == kind);
        let count: i64 = self.lower.text(part(K::NUMBER)?).parse().ok()?;
        let unit = match part(K::IDENTIFIER).map(|n| self.lower.text(n))? {
            "ms" => 1_000_000,
            "s" => 1_000_000_000,
            "m" => 60_000_000_000,
            "h" => DAY / 24,
            "d" => DAY,
            _ => return None,
        };
        count.checked_mul(unit)
    }

    /// `| head 5` and `| tail 5`.
    ///
    /// Sequences are in the order they ended. Of events, a pipe that is not of
    /// the first one's kind counts from where the first would have stopped, also
    /// where there are fewer events: `head 10 | tail 2` is the ninth and the
    /// tenth. Where the query asks for nothing, the first pipe keeps the latest
    /// events whichever it is.
    fn pipes(&mut self, mut plan: Plan, of: Rows, pipes: &[SyntaxNode]) -> Plan {
        let events = of != Rows::Sequences;
        let boxed = |query: &Self, plan: Plan, name: &str, parts: &[SyntaxNode]| {
            let args = parts.iter().skip(1);
            let args = args.map(|n| Argument::Of(Term::text(query.lower.text(n))));
            let of = Boxed::new(name, Why::Unsupported, args.collect());
            Plan::boxed(of, vec![plan], BoxRows::Any)
        };
        let mut kind = None;
        let mut first: Option<(bool, u32)> = None;
        for pipe in pipes {
            let parts = inside(pipe);
            let part = |kind| parts.iter().find(|n| n.kind() == kind);
            let name = part(K::IDENTIFIER).map(|n| self.lower.text(n));
            let name = name.unwrap_or_default();
            let count = part(K::NUMBER).and_then(|n| self.lower.text(n).parse::<u32>().ok());
            let same = *kind.get_or_insert(name) == name;
            let next = match (name, count, first) {
                (_, _, None) if of == Rows::Unsure => boxed(self, plan, name, &parts),
                ("head" | "tail", Some(count), Some((latest, most)))
                    if events && !same && count < most =>
                {
                    first = Some((latest, count));
                    self.after_place(plan, latest, most - count)
                }
                ("head" | "tail", Some(count), _) => {
                    let latest = match of {
                        Rows::Everything => same,
                        _ => name == "tail",
                    };
                    let (_, most) = *first.get_or_insert((latest, count));
                    first = first.map(|(latest, _)| (latest, most.min(count)));
                    let order = if events {
                        self.towards(latest)
                    } else {
                        let by = Term::field("last", None);
                        Order(vec![(by, towards(latest).into(), Place::Last.into())])
                    };
                    plan.keep(Limit::stated(count), Keys::None, order)
                }
                _ => boxed(self, plan, name, &parts),
            };
            plan = self.placed(next, pipe);
            plan = self.lower.s.eased(plan);
        }
        plan
    }

    /// The order of events, or the same from the latest.
    fn towards(&self, latest: bool) -> Order {
        let mut order = self.order();
        for (_, dir, place) in &mut order.0 {
            *dir = towards(latest).into();
            *place = if latest { Place::Last } else { Place::First }.into();
        }
        order
    }

    /// The events after the first `skip`.
    fn after_place(&self, plan: Plan, latest: bool, skip: u32) -> Plan {
        const PLACE: &str = "$place";
        let place = Aggregate::new(PLACE, Agg::RowNumber);
        let place = plan.window(Keys::None, self.towards(latest), Frame::All, vec![place]);
        let of = Term::field(PLACE, None);
        let skip = Term::constant(Constant::Int(i64::from(skip)));
        let after = Predicate::test(of, Op::Gt, vec![skip], Truth::False);
        place.filter(after).without(vec![PLACE.to_owned()])
    }
}

/// Whether every step has as many keys as every other.
fn pair_up<'a>(mut steps: impl Iterator<Item = &'a By>) -> bool {
    let count = steps.next().map(|by| by.terms.len());
    steps.all(|by| Some(by.terms.len()) == count)
}

const fn towards(latest: bool) -> Dir {
    if latest { Dir::Desc } else { Dir::Asc }
}

fn missing_key(optional: bool) -> Choice<MissingKey> {
    if optional {
        MissingKey::Same.into()
    } else {
        MissingKey::Drop.into()
    }
}

/// Whether a step is an event that must not be there: `![…]`.
fn missing(term: &SyntaxNode) -> bool {
    term.descendants()
        .any(|n| n.kind() == K::MISSING_EVENT_OPEN)
}
