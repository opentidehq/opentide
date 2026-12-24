//! A correlation, as a count over a time frame or as a sequence.
//!
//! Each rule that it names gives rows. A `map` over them sets the columns a node here reads, all
//! named `sigma::…` so that none is a field of an event: the keys, the counted values, the rule's
//! number and, over another correlation, the time.
//!
//! Verus: out of scope (rule 5): it mirrors the specification's types and the profile's rows

use opentide_core::ByteSpan;
use opentide_sigma::rule::{Correlation, Scalar, Threshold, Word};

use super::field::{constant, open};
use super::{Rules, boxed, everything};
use crate::form::{
    Agg, Aggregate, Boxed, Choice, Duration, Frame, Json, Keys, Limit, Op, Order, Plan, Predicate,
    Sequence, Step, Term, Value as _, Why, int, list, object, text,
};
use crate::profile::Profile;
use crate::session::Session;
use crate::words::{BoxRows, Dir, Edge, Edges, MissingKey, PickKind, Place, StepTies, Truth};

/// The column of a key.
fn by(field: &str) -> String {
    format!("sigma::by::{field}")
}

/// The column of a counted value.
fn counted(field: &str) -> String {
    format!("sigma::value::{field}")
}

/// When a row happened, where it may be a correlation's.
const TIME: &str = "sigma::time";
/// The times of the first and the last event of a correlation that another one names.
const FIRST: &str = "sigma::first";
const LAST: &str = "sigma::last";
/// Which rule a row is of.
const RULE: &str = "sigma::rule";

/// Why a correlation is a box.
struct Not(&'static str, Why);

type Read<T> = Result<T, Not>;

/// A correlation with everything it needs.
struct Whole<'c> {
    of: &'c Correlation,
    kind: &'c str,
    within: Duration,
    /// Whether a rule it names is a correlation.
    nested: bool,
    /// Whether another correlation names it.
    inner: bool,
}

/// The rows of a correlation.
pub(super) fn lower(rules: &mut Rules<'_>, session: &mut Session<'_>, of: &Correlation) -> Plan {
    let mut inputs: Vec<Plan> = Vec::with_capacity(of.rules.len());
    for word in &of.rules {
        inputs.push(rules.reference(session, word));
    }
    let kept: Vec<Plan> = inputs.iter().map(Plan::again).collect();
    let made = read(rules, of).and_then(|whole| {
        let rows = whole.rows(rules, session.profile, inputs)?;
        whole.meets(session, rows)
    });
    let (at, via) = (session.place(of.at), session.via());
    match made {
        Ok(plan) => plan.at(at, via),
        Err(_) if kept.is_empty() => {
            boxed(session, "correlation", Why::Unresolved, everything(), of.at)
        }
        Err(Not(name, why)) => {
            Plan::boxed(Boxed::new(name, why, Vec::new()), kept, BoxRows::Any).at(at, via)
        }
    }
}

fn read<'c>(rules: &Rules<'_>, of: &'c Correlation) -> Read<Whole<'c>> {
    let kind = of
        .kind
        .as_ref()
        .ok_or(Not("correlation", Why::Unresolved))?;
    if of.unread.is_some() || of.rules.is_empty() {
        return Err(Not("correlation", Why::Unresolved));
    }
    let span = of
        .timespan
        .as_ref()
        .ok_or(Not("correlation.timespan", Why::Unresolved))?;
    let seconds = match span.unit {
        's' => 1,
        'm' => 60,
        'h' => 3_600,
        'd' => 86_400,
        'w' => 604_800,
        // A twelfth of a mean year of the Gregorian calendar, and the year, as pySigma has them.
        'M' => 2_629_746,
        'y' => 31_556_952,
        _ => return Err(Not("correlation.timespan", Why::Unsupported)),
    };
    let within = span
        .count
        .checked_mul(seconds)
        .filter(|s| *s > 0 && s.checked_mul(1_000_000_000).is_some())
        .ok_or(Not("correlation.timespan", Why::Unsupported))?;
    Ok(Whole {
        of,
        kind: &kind.text,
        within: Duration::seconds(within),
        nested: of.rules.iter().any(|word| rules.is_correlation(word)),
        inner: rules.open.len() > 1,
    })
}

/// What a filter compares with a threshold.
struct Rows {
    plan: Plan,
    /// The columns of a count for each reading: every one of the first list, or of the second.
    counts: Vec<Vec<String>>,
}

impl Whole<'_> {
    /// The field of a rule that a name of the correlation is: an alias, or itself.
    fn field<'n>(&'n self, rules: &Rules<'_>, name: &'n Word, rule: &Word) -> Read<&'n str> {
        let Some(alias) = self.of.aliases.iter().find(|a| a.name.text == name.text) else {
            return Ok(&name.text);
        };
        alias
            .fields
            .iter()
            .find(|(of, _)| rules.same(&of.text, &rule.text))
            .map(|(_, field)| field.text.as_str())
            .ok_or(Not("correlation.aliases", Why::Unresolved))
    }

    /// The field in the rows of a rule. Those of a correlation have its keys, and those of one that
    /// counts the event's own fields too.
    fn column(&self, rules: &Rules<'_>, name: &Word, rule: &Word) -> Read<Term> {
        let field = self.field(rules, name, rule)?;
        let Some(inner) = rules.correlation(rule) else {
            return Ok(Term::field(field, None));
        };
        if inner.group_by.iter().any(|key| key.text == field) {
            return Ok(Term::field(&by(field), None));
        }
        match inner.kind.as_ref().map(|k| k.text.as_str()) {
            Some(kind) if !kind.starts_with("temporal") => Ok(Term::field(field, None)),
            _ => Err(Not("correlation.group-by", Why::Unsupported)),
        }
    }

    /// The rows of each rule with the columns that this correlation reads.
    fn inputs(&self, rules: &Rules<'_>, profile: &Profile, inputs: Vec<Plan>) -> Read<Vec<Plan>> {
        let of = self.of;
        let fields = of.condition.iter().flat_map(|c| once_each(&c.fields));
        let mut made = Vec::with_capacity(inputs.len());
        for (n, (plan, rule)) in inputs.into_iter().zip(&of.rules).enumerate() {
            let mut set = Vec::new();
            for key in self.keys() {
                let column = self.column(rules, key, rule)?;
                set.push((by(&key.text), value(profile, &column)));
            }
            for field in fields.clone() {
                let column = self.column(rules, field, rule)?;
                let term = if self.kind == "value_count" {
                    value(profile, &column)
                } else {
                    number(&column)
                };
                set.push((counted(&field.text), term));
            }
            if self.kind.starts_with("temporal") {
                set.push((RULE.to_owned(), Term::text(&n.to_string())));
            }
            if self.nested {
                let time = if rules.is_correlation(rule) {
                    let why = profile.unknown("nested_time");
                    Term::open(&why, Term::field(LAST, None), Term::field(FIRST, None))
                } else {
                    Term::field("$time", None)
                };
                set.push((TIME.to_owned(), time));
            }
            made.push(if set.is_empty() { plan } else { plan.map(set) });
        }
        Ok(made)
    }

    /// The keys, each once.
    fn keys(&self) -> Vec<&Word> {
        once_each(&self.of.group_by)
    }

    fn time(&self) -> Term {
        Term::field(if self.nested { TIME } else { "$time" }, None)
    }

    fn rows(&self, rules: &Rules<'_>, profile: &Profile, inputs: Vec<Plan>) -> Read<Rows> {
        let of = self.of;
        let condition = of.condition.as_ref();
        let fields: &[Word] = condition.map_or(&[], |c| &c.fields);
        let counts = match self.kind {
            "temporal" | "temporal_ordered" => {
                if !fields.is_empty() {
                    return Err(Not("correlation.condition.field", Why::Unsupported));
                }
                let every = condition.is_none_or(|c| only_all(c, of.rules.len()));
                if every {
                    let steps = self.inputs(rules, profile, inputs)?;
                    return Ok(Rows {
                        plan: self.sequence(profile, steps),
                        counts: Vec::new(),
                    });
                }
                if self.kind == "temporal_ordered" {
                    return Err(Not("temporal_ordered", Why::Unsupported));
                }
                vec![vec![Agg::Distinct(Term::field(RULE, None))]]
            }
            "event_count" => {
                if !fields.is_empty() {
                    return Err(Not("correlation.condition.field", Why::Unsupported));
                }
                if self.nested {
                    return Err(Not("event_count", Why::Unsupported));
                }
                vec![vec![Agg::Distinct(Term::field("$id", None))]]
            }
            "value_count" => distinct(fields)?,
            "value_sum" | "value_avg" | "value_percentile" | "value_median" => {
                self.number(profile, fields)?
            }
            _ => return Err(Not("correlation.type", Why::Unsupported)),
        };
        if condition.is_none_or(|c| c.compare.is_empty()) {
            return Err(Not("correlation.condition", Why::Unresolved));
        }
        let mut inputs = self.inputs(rules, profile, inputs)?;
        let input = match (inputs.pop(), inputs.is_empty()) {
            (Some(one), true) => one,
            (last, _) => {
                inputs.extend(last);
                Plan::union(inputs)
            }
        };
        Ok(self.windows(profile, input, counts))
    }

    /// One aggregate of a field's numbers.
    fn number(&self, profile: &Profile, fields: &[Word]) -> Read<Vec<Vec<Agg>>> {
        let [field] = fields else {
            return Err(Not("correlation.condition.field", Why::Unresolved));
        };
        let of = Term::field(&counted(&field.text), None);
        let percentile = |of, p| {
            use crate::words::Method;
            let why = profile.unknown("percentile");
            Agg::Percentile(of, p, Choice::open(&why, Method::Nearest, Method::Linear))
        };
        Ok(vec![vec![match self.kind {
            "value_sum" => Agg::Sum(of),
            "value_avg" => Agg::Avg(of),
            "value_median" => percentile(of, int(50)),
            _ => {
                let given = self
                    .of
                    .condition
                    .as_ref()
                    .and_then(|c| c.percentile.as_ref());
                match given.map(|p| &p.of) {
                    Some(Scalar::Int(p)) if (0..=100).contains(p) => percentile(of, int(*p)),
                    _ => return Err(Not("value_percentile", Why::Unresolved)),
                }
            }
        }]])
    }

    /// The aggregates over the time frame that ends at each event, and over the one of a grid that
    /// it lies in.
    fn windows(&self, profile: &Profile, input: Plan, counts: Vec<Vec<Agg>>) -> Rows {
        let mut names = Vec::with_capacity(counts.len());
        let mut aggs = Vec::new();
        for reading in counts {
            let mut of = Vec::with_capacity(reading.len());
            for agg in reading {
                let name = format!("sigma::count::{}", aggs.len() + 1);
                aggs.push(Aggregate::new(&name, agg));
                of.push(name);
            }
            names.push(of);
        }
        let fixed = aggs
            .iter()
            .map(|agg| {
                let name = match crate::form::under(agg.draft(), "name").map(|n| &n.kind) {
                    Some(opentide_mir::Kind::Str(name)) => format!("{name}::fixed"),
                    _ => String::new(),
                };
                agg.again().with("name", name.as_str())
            })
            .collect::<Vec<_>>();
        if self.inner {
            aggs.push(Aggregate::new(FIRST, Agg::Min(self.time())));
        }
        let edges = object(vec![
            (
                "span",
                list(vec![text(&format!("-{}", self.within.text())), text("0s")]),
            ),
            ("of", self.time().json()),
            (
                "edges",
                Choice::open(&profile.unknown("edge"), Edges::Closed, Edges::LeftOpen).json(),
            ),
        ]);
        let keys = || {
            self.keys()
                .into_iter()
                .map(|key| Term::field(&by(&key.text), None))
                .collect::<Vec<_>>()
        };
        let mut binned = keys();
        binned.push(Term::call("bin", vec![self.time()]).with("width", self.within));
        let plan = input
            .window(
                self.keyed(profile, keys()),
                Order::default(),
                Frame::All,
                aggs,
            )
            .with("frame", edges)
            .window(
                self.keyed(profile, binned),
                Order::default(),
                Frame::All,
                fixed,
            );
        let plan = if self.inner {
            plan.map(vec![(LAST.to_owned(), self.time())])
        } else {
            plan
        };
        Rows {
            plan,
            counts: names,
        }
    }

    #[expect(clippy::unused_self, reason = "one of the correlation's parts")]
    fn keyed(&self, profile: &Profile, of: Vec<Term>) -> Keys<Term> {
        Keys::by(of, missing_key(profile))
    }

    /// A row for each time that every rule matched within the time frame.
    fn sequence(&self, profile: &Profile, inputs: Vec<Plan>) -> Plan {
        let keys = self.keys();
        let steps = inputs
            .into_iter()
            .enumerate()
            .map(|(n, plan)| {
                let key = keys
                    .iter()
                    .map(|k| Term::field(&by(&k.text), None))
                    .collect();
                Step::new(&(n + 1).to_string(), plan, key)
            })
            .collect();
        let ordered = self.kind == "temporal_ordered";
        let edge = Choice::open(&profile.unknown("edge"), Edge::Stays, Edge::Splits);
        let plan = Plan::sequence(
            steps,
            Sequence {
                order: Order(vec![(self.time(), Dir::Asc.into(), Place::Last.into())]),
                ties: if ordered {
                    let why = profile.unknown("same_time");
                    Choice::open(&why, StepTies::Apart, StepTies::Together)
                } else {
                    StepTies::Together.into()
                },
                within: Some((Limit::stated(self.within), edge)),
                pick: Choice::open(
                    &profile.unknown("occurrences"),
                    PickKind::Every,
                    PickKind::One,
                ),
                missing_key: (!keys.is_empty()).then(|| missing_key(profile)),
            },
        );
        let plan = if ordered {
            let why = profile.unknown("same_event");
            plan.with("reuse", Choice::open(&why, false, true))
        } else {
            plan.with("in_order", false).with("reuse", true)
        };
        if !self.inner {
            return plan;
        }
        let mut set: Vec<(String, Term)> = keys
            .iter()
            .map(|k| {
                let name = by(&k.text);
                let of = Term::field(&format!("1.{name}"), None);
                (name, of)
            })
            .collect();
        set.push((FIRST.to_owned(), Term::field("first", None)));
        set.push((LAST.to_owned(), Term::field("last", None)));
        plan.map(set)
    }

    /// The rows at which the condition holds.
    fn meets(&self, session: &Session<'_>, rows: Rows) -> Read<Plan> {
        if rows.counts.is_empty() {
            return Ok(rows.plan);
        }
        let Some(condition) = &self.of.condition else {
            return Err(Not("correlation.condition", Why::Unresolved));
        };
        let profile = session.profile;
        let reading = |end: &str| -> Read<Predicate> {
            let mut readings = Vec::with_capacity(rows.counts.len());
            for columns in &rows.counts {
                let mut all = Vec::new();
                for column in columns {
                    for (op, than) in &condition.compare {
                        all.push(compare(&format!("{column}{end}"), &op.text, &than.of)?);
                    }
                }
                let one = if all.len() == 1 { all.pop() } else { None };
                readings.push(one.unwrap_or_else(|| Predicate::all(all)));
            }
            Ok(match (readings.pop(), readings.is_empty()) {
                (Some(one), true) => one,
                (last, _) => {
                    readings.extend(last);
                    let all: Vec<Json> = readings.into_iter().map(|p| p.json()).collect();
                    Predicate::from_json(open(profile, "value_fields", all))
                }
            })
        };
        let meets = Predicate::open(
            &profile.unknown("time_frame"),
            reading("")?,
            reading("::fixed")?,
        );
        let at: ByteSpan = session.place(condition.at);
        Ok(rows.plan.filter(meets.at(at, session.via())))
    }
}

/// Some names without repeats.
fn once_each(of: &[Word]) -> Vec<&Word> {
    let mut all: Vec<&Word> = Vec::with_capacity(of.len());
    for word in of {
        if !all.iter().any(|w| w.text == word.text) {
            all.push(word);
        }
    }
    all
}

/// Whether a condition holds when every rule matched, and at no smaller number.
fn only_all(condition: &Threshold, rules: usize) -> bool {
    let holds = |count: usize| {
        let Ok(count) = i32::try_from(count) else {
            return false;
        };
        let count = f64::from(count);
        condition.compare.iter().all(|(op, than)| {
            #[expect(
                clippy::cast_precision_loss,
                reason = "a number of rules is small; a larger threshold stays larger"
            )]
            let than = match than.of {
                Scalar::Int(n) => n as f64,
                Scalar::Real(x) => x,
                _ => return false,
            };
            match op.text.as_str() {
                "gt" => count > than,
                "gte" => count >= than,
                "lt" => count < than,
                "lte" => count <= than,
                "eq" => count.total_cmp(&than).is_eq(),
                "neq" => count.total_cmp(&than).is_ne(),
                _ => false,
            }
        })
    };
    !condition.compare.is_empty() && holds(rules) && !(1..rules).any(holds)
}

/// A count of different values, and for several fields each way to read that.
fn distinct(fields: &[Word]) -> Read<Vec<Vec<Agg>>> {
    let term = |field: &Word| Term::field(&counted(&field.text), None);
    match fields {
        [] => Err(Not("correlation.condition.field", Why::Unresolved)),
        [one] => Ok(vec![vec![Agg::Distinct(term(one))]]),
        several => {
            let there = several
                .iter()
                .map(|f| Predicate::present(term(f)))
                .collect();
            let values = Term::call("list", several.iter().map(term).collect());
            let whole = Term::choose(vec![(Predicate::all(there), values)], None);
            // An absent value is one too: `=` before each that is there keeps it apart from "".
            let marked = several
                .iter()
                .map(|f| {
                    let of = Term::call("concat", vec![Term::text("="), term(f)]);
                    Term::call("coalesce", vec![of, Term::text("")])
                })
                .collect();
            let any = Term::call("list", marked);
            Ok(vec![
                vec![Agg::Distinct(whole)],
                vec![Agg::Distinct(any)],
                several.iter().map(|f| Agg::Distinct(term(f))).collect(),
            ])
        }
    }
}

/// A value as a number: a whole one where it is that, so that a large one keeps every digit.
fn number(of: &Term) -> Term {
    let whole = Term::call("cast", vec![of.again()])
        .with("to", "int")
        .with("fraction", "missing");
    let real = Term::call("cast", vec![of.again()]).with("to", "real");
    Term::call("coalesce", vec![whole, real])
}

/// A value that is compared as a key.
fn value(profile: &Profile, of: &Term) -> Term {
    let as_text = || Term::call("cast", vec![of.again()]).with("to", "string");
    let lower = Term::call("lower", vec![as_text()]).with("case", "ascii");
    Term::open(&profile.unknown("key_case"), as_text(), lower)
}

fn missing_key(profile: &Profile) -> Choice<MissingKey> {
    let why = profile.unknown("missing_key");
    Choice::open(&why, MissingKey::Drop, MissingKey::Same)
}

fn compare(column: &str, op: &str, than: &Scalar) -> Read<Predicate> {
    let (op, negated) = match op {
        "gt" => (Op::Gt, false),
        "gte" => (Op::Ge, false),
        "lt" => (Op::Lt, false),
        "lte" => (Op::Le, false),
        "eq" => (Op::Eq(None), false),
        "neq" => (Op::Eq(None), true),
        _ => return Err(Not("correlation.condition", Why::Unsupported)),
    };
    let than = Some(than)
        .filter(|n| matches!(n, Scalar::Int(_) | Scalar::Real(_)))
        .and_then(constant)
        .ok_or(Not("correlation.condition", Why::Unsupported))?;
    // Without a value there is nothing to compare, so neither a test nor its opposite holds.
    let made = Predicate::test(Term::field(column, None), op, vec![than], Truth::Unknown);
    Ok(if negated { made.negated() } else { made })
}
