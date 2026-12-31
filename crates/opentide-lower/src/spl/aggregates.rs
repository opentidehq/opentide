//! The functions of `stats` and its kin.
//!
//! Verus: out of scope (rule 5): what Splunk counts, which moves with Splunk

use opentide_spl::SyntaxKind as K;
use opentide_spl::SyntaxNode as Node;

use super::Lowering;
use super::expression::{Made, Val, is, matches};
use super::table::{Column, Kind, Table, element, number, whole};
use super::tree::{self, nodes, text};
use crate::form::{
    Agg, Aggregate, Choice, Constant, From as Who, Limit, Op, Order, Predicate, Term, int,
};
use crate::profile::Lowers;
use crate::words::{Dir, Method, OfOne, Over, Place};

/// What a list of aggregates makes: the aggregates, and the columns computed
/// from those whose names start with `$`.
#[derive(Default)]
pub(super) struct Aggregates {
    pub all: Vec<Aggregate>,
    pub after: Vec<(String, Term)>,
    pub columns: Vec<(String, Column)>,
    hidden: Vec<String>,
}

impl Aggregates {
    fn hide(&mut self, agg: Agg, of: &Read) -> Term {
        let name = format!("$a{}", self.hidden.len());
        self.all.push(of.over(Aggregate::new(&name, agg)));
        self.hidden.push(name.clone());
        Term::field(&name, None)
    }

    /// How many rows meet a test.
    fn hide_rows(&mut self, meets: Predicate) -> Term {
        let name = format!("$a{}", self.hidden.len());
        self.all.push(Aggregate::new(&name, Agg::Rows).only(meets));
        self.hidden.push(name.clone());
        Term::field(&name, None)
    }

    pub(super) fn hidden(&self) -> &[String] {
        &self.hidden
    }
}

/// What an aggregate reads.
struct Read {
    of: Option<Val>,
    test: Option<Predicate>,
}

impl Read {
    fn over(&self, agg: Aggregate) -> Aggregate {
        match &self.test {
            Some(test) => agg.only(test.again()),
            None => agg,
        }
    }
}

/// `p95`, `perc99.9`, `exactperc50`: the function and the number in its name.
pub(super) fn percent(name: &str) -> Option<(&str, crate::form::Json)> {
    let at = name.find(|c: char| c.is_ascii_digit())?;
    let (word, number) = name.split_at(at);
    let word = match word {
        "p" | "perc" | "exactperc" | "upperperc" => word,
        _ => return None,
    };
    let of = super::expression::constant(number);
    let (value, _) = of.term.as_constant()?;
    let within = number.parse::<f64>().is_ok_and(|n| n > 0.0 && n < 100.0);
    within.then(|| (word, crate::form::copy(value)))
}

/// What makes two aggregates the same to Splunk, whatever their columns are
/// called: the function, under one of its names, and the text it reads.
fn same(item: &Node) -> String {
    let parts = nodes(item);
    let Some(call) = parts.first() else {
        return String::new();
    };
    let (word, of) = match (call.kind(), nodes(call).as_slice()) {
        (K::FUNCTION_CALL, [word, of]) if of.kind() == K::FUNCTION_CALL => (text(word), text(of)),
        (K::FUNCTION_CALL, [word, of]) => (text(word), tree::name(of)),
        (K::FUNCTION_CALL, [word]) => (text(word), String::new()),
        _ => (text(call), String::new()),
    };
    let word = word.to_lowercase();
    let word = match (word.as_str(), percent(&word)) {
        (_, Some((kind, _))) => {
            // `p50.0` is `perc50`.
            let part = word
                .trim_start_matches(kind)
                .parse::<f64>()
                .unwrap_or_default();
            let kind = if kind == "p" { "perc" } else { kind };
            format!("{kind}{part}")
        }
        ("c", _) => "count".to_owned(),
        ("mean", _) => "avg".to_owned(),
        ("distinct_count", _) => "dc".to_owned(),
        _ => word,
    };
    format!("{word}({of})")
}

/// A number written with a point or an exponent.
const FRACTION: &str = r"^[+-]?(\d+\.\d*|\.\d+|\d+[eE][+-]?\d+)$";

impl Lowering<'_> {
    /// The aggregates of a stage; `None` where one of them has no lowering, so
    /// that the stage is a box.
    pub(super) fn aggregates(&mut self, items: &[Node], table: &Table) -> Option<Aggregates> {
        let mut made = Aggregates::default();
        let mut later: Vec<String> = items.iter().rev().map(same).collect();
        for item in items {
            // One function of one field, written twice, has only its last
            // column.
            if later.pop().is_some_and(|of| later.contains(&of)) {
                let at = self.place(item).0;
                self.session.leave_out(
                    at,
                    "the same function is asked for again, which replaces it",
                );
                continue;
            }
            if item.kind() != K::AGGREGATE_ITEM {
                return None;
            }
            // `count, sum(x) as s` may be one item or several.
            let parts = nodes(item);
            let named = tree::has(item, K::AS_KW);
            let (call, alias) = match parts.as_slice() {
                [call] if !named => (call, None),
                [call, alias] if named => (call, Some(alias)),
                _ => return None,
            };
            if call.kind() == K::GLOB
                || alias.is_some_and(|a| a.kind() == K::GLOB || tree::joins(a))
            {
                return None;
            }
            self.aggregate(call, alias, table, &mut made)?;
        }
        (!made.columns.is_empty()).then_some(made)
    }

    fn aggregate(
        &mut self,
        call: &Node,
        alias: Option<&Node>,
        table: &Table,
        made: &mut Aggregates,
    ) -> Option<()> {
        let (written, arg) = match call.kind() {
            K::FUNCTION_CALL => {
                let parts = nodes(call);
                match parts.as_slice() {
                    [name] => (text(name), None),
                    [name, arg] => (text(name), Some(arg.clone())),
                    _ => return None,
                }
            }
            K::IDENTIFIER => (text(call), None),
            _ => return None,
        };
        let name = match alias {
            Some(alias) => tree::name(alias),
            None => match &arg {
                Some(arg) => format!("{written}({})", tree::name(arg)),
                None => written.clone(),
            },
        };
        if made.columns.iter().any(|(n, _)| *n == name) {
            return None;
        }
        let function = written.to_lowercase();
        let read = match &arg {
            None => Read {
                of: None,
                test: None,
            },
            Some(arg) if arg.kind() == K::FUNCTION_CALL => {
                let parts = nodes(arg);
                let [eval, inner] = parts.as_slice() else {
                    return None;
                };
                if tree::word(eval) != "eval" {
                    return None;
                }
                match self.made(inner, table) {
                    // Placed again as a condition, for its connectives.
                    Made::Test(_) => Read {
                        of: None,
                        test: Some(self.test(inner, table)),
                    },
                    Made::Value(of) => Read {
                        of: Some(of),
                        test: None,
                    },
                }
            }
            Some(arg) if matches!(arg.kind(), K::IDENTIFIER | K::STR) => {
                let mut of = self.field(&tree::name(arg), table);
                let (span, via) = self.place(arg);
                of.term = of.term.at(span, &via);
                Read {
                    of: Some(of),
                    test: None,
                }
            }
            Some(_) => return None,
        };
        let (kind, list) = self.function(&function, &read, &name, table, made)?;
        made.columns.push((
            name,
            Column {
                kind,
                list,
                evaluated: false,
            },
        ));
        Some(())
    }

    #[expect(clippy::too_many_lines, reason = "one arm for each function")]
    fn function(
        &mut self,
        function: &str,
        read: &Read,
        name: &str,
        table: &Table,
        made: &mut Aggregates,
    ) -> Option<(Kind, bool)> {
        let (word, p) = match percent(function) {
            Some((word, p)) => (word, Some(p)),
            None => (function, None),
        };
        let row = self.session.profile.row("aggregate", word)?;
        if !matches!(row.lowers, Lowers::Code(_)) {
            return None;
        }
        let put = |made: &mut Aggregates, agg: Aggregate| {
            made.all.push(read.over(agg));
        };
        let each = |agg: Agg| Aggregate::new(name, agg).with("elements", "each");
        if matches!(word, "count" | "c") {
            match &read.of {
                None => put(made, Aggregate::new(name, Agg::Rows)),
                Some(of) => put(made, each(Agg::Count(of.plain()))),
            }
            return Some((Kind::Num, false));
        }
        let one = Column::one(Kind::Num);
        if let "earliest_time" | "latest_time" = word {
            let of = read.of.as_ref()?;
            let there = Predicate::present(of.term.again());
            let time = table.time()?;
            let agg = if word == "earliest_time" {
                Agg::Min(time)
            } else {
                Agg::Max(time)
            };
            made.all.push(Aggregate::new(name, agg).only(there));
            return Some((Kind::Time, false));
        }
        let of = read.of.as_ref()?;
        let value = || of.plain();
        let time = of.kind == Kind::Time;
        match word {
            "dc" | "distinct_count" => put(made, each(Agg::Distinct(value()))),
            "estdc" => put(made, each(Agg::Distinct(value())).estimate(None)),
            "sum" => put(made, each(Agg::Sum(value()))),
            "avg" | "mean" => put(made, each(Agg::Avg(value()))),
            "sumsq" => {
                let square = Term::call("multiply", vec![Term::element("it"), Term::element("it")]);
                let squares = Term::call("list_map", vec![value()])
                    .with("as", "it")
                    .with("do", square);
                put(made, each(Agg::Sum(squares)));
            }
            "var" => put(
                made,
                each(Agg::Variance(value(), Over::Sample, OfOne::Zero)),
            ),
            "varp" => put(
                made,
                each(Agg::Variance(value(), Over::Population, OfOne::Zero)),
            ),
            "stdev" => put(made, each(Agg::Stdev(value(), Over::Sample, OfOne::Zero))),
            "stdevp" => put(
                made,
                each(Agg::Stdev(value(), Over::Population, OfOne::Zero)),
            ),
            "min" | "max" => return Some(self.extreme(word == "min", of, read, name, made)),
            "range" => {
                if time {
                    let low = made.hide(Agg::Min(value()), read);
                    let high = made.hide(Agg::Max(value()), read);
                    let of = Term::call("subtract", vec![high, low]);
                    made.after.push((name.to_owned(), of));
                } else {
                    let low = made.hide(Agg::Min(numbers(value())), read);
                    let high = made.hide(Agg::Max(numbers(value())), read);
                    each_of(made, 2);
                    let of = Term::call("subtract", vec![high, low]);
                    made.after.push((name.to_owned(), of));
                }
            }
            "p" | "perc" => {
                // "If there are more than 1000 distinct values … an
                // approximation."
                let agg = each(Agg::Percentile(value(), p?, Choice::of(Method::Linear)));
                put(made, agg.estimate(Some(("exact_up_to", int(1000)))));
            }
            "median" => {
                // Of whole numbers it is a whole number too, a half upwards.
                let half = Term::constant(Constant::Real(0.5));
                let middle = Agg::Percentile(value(), int(50), Choice::of(Method::Linear));
                let middle = made.hide(middle, read);
                each_of(made, 1);
                let up = Term::call("floor", vec![Term::call("add", vec![middle.again(), half])]);
                let of = if of.whole {
                    up
                } else if of.field {
                    let fraction = matches(of.plain(), FRACTION);
                    let rows = made.hide_rows(fraction);
                    let none = is(rows, Op::Eq(None), whole(0));
                    Term::choose(vec![(none, up)], Some(middle))
                } else {
                    return None;
                };
                made.after.push((name.to_owned(), of));
            }
            "exactperc" => {
                let part = Term::call("divide", vec![Term::from_json(constant(p?)), whole(100)])
                    .with("result", "real");
                let all = made.hide(Agg::List(numbers(value())), read);
                each_of(made, 1);
                let size = Term::call("size", vec![all.again()]);
                let at = Term::call("floor", vec![Term::call("multiply", vec![size, part])]);
                let sorted = Term::call("list_sort", vec![all]);
                let of = Term::call("get", vec![sorted, at]);
                made.after.push((name.to_owned(), of));
            }
            "values" => {
                let text = Term::call("cast", vec![value()])
                    .with("to", "string")
                    .with("lists", "each");
                let term = if of.kind == Kind::Text { value() } else { text };
                let order = Order(vec![(
                    Term::element("value"),
                    Choice::of(Dir::Asc),
                    Choice::of(Place::Last),
                )]);
                put(
                    made,
                    each(Agg::Set(term))
                        .with("order", order)
                        .with("empty", "missing"),
                );
                return Some((Kind::Text, true));
            }
            "list" => {
                put(
                    made,
                    each(Agg::List(value()))
                        .with("max", Limit::by(Who::Default, 100_u32))
                        .with("order", table.running(self.session.profile))
                        .with("empty", "missing"),
                );
                return Some((Kind::Text, true));
            }
            "first" | "last" | "earliest" | "latest" => {
                // Splunk's stream has no order it promises; `earliest` and
                // `latest` go by time.
                let by_time = matches!(word, "earliest" | "latest");
                let order = if by_time {
                    Choice::of(super::table::ordered(std::iter::once((
                        table.time()?,
                        false,
                    ))))
                } else {
                    table.running(self.session.profile)
                };
                let one = if of.list {
                    element(of.term.again(), if by_time { 0 } else { -1 })
                } else {
                    of.term.again()
                };
                let agg = if matches!(word, "first" | "earliest") {
                    Agg::First(one, order)
                } else {
                    Agg::Last(one, order)
                };
                put(made, Aggregate::new(name, agg));
                return Some((of.kind, false));
            }
            _ => return None,
        }
        Some((one.kind, one.list))
    }

    /// `min` and `max`: of the numbers where there is one, else of the texts.
    fn extreme(
        &mut self,
        min: bool,
        of: &Val,
        read: &Read,
        name: &str,
        made: &mut Aggregates,
    ) -> (Kind, bool) {
        let agg = |of: Term| if min { Agg::Min(of) } else { Agg::Max(of) };
        match of.kind {
            Kind::Time => {
                let one = Aggregate::new(name, agg(of.term.again()));
                made.all.push(read.over(one));
                (Kind::Time, false)
            }
            Kind::Num => {
                let one = Aggregate::new(name, agg(of.term.again())).with("elements", "each");
                made.all.push(read.over(one));
                (Kind::Num, false)
            }
            _ => {
                let least = made.hide(agg(numbers(of.term.again())), read);
                let text = made.hide(agg(of.term.again()), read);
                each_of(made, 2);
                let of = Term::call("coalesce", vec![least, text]);
                made.after.push((name.to_owned(), of));
                (Kind::Text, false)
            }
        }
    }
}

fn constant(of: crate::form::Json) -> crate::form::Json {
    crate::form::object(vec![("const", of)])
}

/// The numbers among a field's values.
fn numbers(of: Term) -> Term {
    number(of).with("lists", "each")
}

/// The last so many aggregates read each value of a list.
fn each_of(made: &mut Aggregates, last: usize) {
    let from = made.all.len().saturating_sub(last);
    let changed: Vec<Aggregate> = made
        .all
        .drain(from..)
        .map(|a| a.with("elements", "each"))
        .collect();
    made.all.extend(changed);
}
