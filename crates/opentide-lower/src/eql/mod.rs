//! EQL (#4520): an event query, a sequence or a sample, and its pipes. Its
//! profile is `data/catalogs/eql/mir/`.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees; `crate::seal` checks what
//! comes out

mod condition;
mod value;

use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_eql::reading::{field, span, string_value};
use opentide_eql::{SyntaxKind as K, SyntaxNode};

use self::condition::{Lower, connectives, has, inside, settled};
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
        K::EVENT_QUERY if has_everything(&query) => Rows::Everything,
        K::EVENT_QUERY => Rows::Events,
        _ => Rows::Sequences,
    };
    let plan = work.pipes(plan, of, &pipes);
    work.lower.s.finish(plan)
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
}

/// Whether an event query is `any where true`, or says the same without a field.
fn has_everything(query: &SyntaxNode) -> bool {
    let parts = inside(query);
    parts.first().is_some_and(|n| n.kind() == K::ANY)
        && parts.get(1).is_none_or(|n| settled(n) == Some(true))
}

/// One query at work.
struct Query<'q, 'c> {
    lower: Lower<'q>,
    context: Context<'c>,
}

/// The keys of a sequence or a sample.
struct By {
    /// What they are.
    terms: Vec<Term>,
    /// Those an event has to have.
    needed: Vec<Term>,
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

    /// The order of the events: their time, and the field that breaks ties.
    fn order(&self) -> Order {
        let time = match self.context.timestamp {
            None | Some("@timestamp") => "$time".to_owned(),
            Some(other) => stored(other),
        };
        let mut keys = vec![(
            Term::field(&time, None),
            Dir::Asc.into(),
            Place::Last.into(),
        )];
        if let Some(name) = self.context.tiebreaker {
            let by = Term::field(&stored(name), None);
            keys.push((by, Dir::Asc.into(), Place::Last.into()));
        }
        Order(keys)
    }

    /// The keys that `by` names, those of the whole query first.
    fn keys(&self, nodes: &[Option<SyntaxNode>]) -> By {
        let mut by = By {
            terms: Vec::new(),
            needed: Vec::new(),
        };
        for key in nodes.iter().flatten().flat_map(inside) {
            let term = match field(&key, self.lower.source) {
                Some((name, optional)) if key.kind() == K::FIELD => {
                    let term = self.lower.column(&name);
                    if !optional {
                        by.needed.push(term.again());
                    }
                    term
                }
                // Elasticsearch takes only fields.
                _ => Term::boxed(Boxed::new(
                    "by",
                    Why::Unsupported,
                    vec![Argument::Of(Term::text(self.lower.text(&key)))],
                )),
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
    fn step(&mut self, term: &SyntaxNode, by: &By, optional: bool) -> Plan {
        let events = inside(term).into_iter().find(|n| n.kind() == K::SUBQUERY);
        let plan = match events {
            Some(events) => self.events(&events),
            None => self.source(),
        };
        if !optional || by.needed.is_empty() {
            return plan;
        }
        let have = by.needed.iter().map(|key| Predicate::present(key.again()));
        plan.filter(Predicate::all(have.collect()))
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
        let mut steps = Vec::new();
        let mut keyed = false;
        for (n, term) in terms.iter().enumerate() {
            let own = inside(term).into_iter().find(|n| n.kind() == K::JOIN_KEYS);
            let by = self.keys(&[shared.clone(), own]);
            keyed |= !by.terms.is_empty();
            let events = self.step(term, &by, optional);
            let events = self.placed(events, term);
            let step = Step::new(&(n + 1).to_string(), events, by.terms);
            let step = match self.runs(term) {
                Some(runs) if runs > 1 => step.with("times", int(runs)),
                _ => step,
            };
            let step = if missing(term) {
                // A missing event is looked for by time alone, so one at the time
                // of an event beside it is not between them.
                step.forbidden().with("ties", StepTies::Apart)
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
            let events = self.step(&term, &by, optional);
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
        let terms = parts.iter().filter(|n| n.kind() == K::JOIN_TERM);
        let mut steps = Vec::new();
        let mut keyed = false;
        for (n, term) in terms.enumerate() {
            let own = inside(term).into_iter().find(|n| n.kind() == K::JOIN_KEYS);
            let by = self.keys(&[shared.clone(), own]);
            keyed |= !by.terms.is_empty();
            let events = self.step(term, &by, optional);
            let events = self.placed(events, term);
            let step = Step::new(&(n + 1).to_string(), events, by.terms);
            steps.push(step);
        }
        let plan = Plan::sequence(
            steps,
            Sequence {
                order: self.order(),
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
                _ => {
                    let args = parts.iter().skip(1);
                    let args = args.map(|n| Argument::Of(Term::text(self.lower.text(n))));
                    let of = Boxed::new(name, Why::Unsupported, args.collect());
                    Plan::boxed(of, vec![plan], BoxRows::Any)
                }
            };
            plan = self.placed(next, pipe);
        }
        plan
    }

    /// The order of events, or the same from the latest.
    fn towards(&self, latest: bool) -> Order {
        let mut order = self.order();
        for (_, dir, _) in &mut order.0 {
            *dir = towards(latest).into();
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
