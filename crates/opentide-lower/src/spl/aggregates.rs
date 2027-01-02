//! The functions of `stats` and its kin.

use super::Lowering;
use super::counted_amounts::{amounts, one_amount};
use super::expression::{Made, Val, is};
use super::mixed::LEAST_LONG;
use super::plain::{Aggregation, Item, Reads};
use super::table::{Column, Kind, Table, element, number, whole};
use crate::form::{
    Agg, Aggregate, Choice, Constant, From as Who, Limit, Op, Order, Predicate, Term, int,
};
use crate::profile::Lowers;
use crate::words::{Case, Dialect, Dir, Method, OfOne, Over, Place, TextUnit};

/// What a list of aggregates makes: the aggregates, and the columns computed
/// from those whose names start with `$`.
#[derive(Default)]
pub(super) struct Aggregates {
    pub all: Vec<Aggregate>,
    pub after: Vec<(String, Term)>,
    pub columns: Vec<(String, Column)>,
    hidden: Vec<String>,
    /// Whether they are asked of the last so many rows of a stream.
    last_rows: bool,
}

impl Aggregates {
    // unproved(pending #5244)
    fn hide(&mut self, agg: Agg, of: &Read) -> Term {
        let name = format!("$a{}", self.hidden.len());
        self.all.push(of.over(Aggregate::new(&name, agg)));
        self.hidden.push(name.clone());
        Term::field(&name, None)
    }

    /// Whether one of them reads a column that one of them makes.
    // unproved(pending #5244): `beside::reads_as_came` is what is proved of it
    pub(super) fn reads_back(&self, table: &Table) -> bool {
        let mut reads = Vec::new();
        for one in &self.all {
            super::stages::fields_of(one.draft(), &mut reads);
        }
        let mut made = Vec::new();
        for (name, _) in &self.columns {
            super::stages::fields_of(table.read(name).draft(), &mut made);
        }
        made.iter().any(|name| reads.contains(name))
    }

    /// How many rows meet a test.
    // unproved(pending #5244)
    fn hide_rows(&mut self, meets: Predicate) -> Term {
        let name = format!("$a{}", self.hidden.len());
        self.all.push(Aggregate::new(&name, Agg::Rows).only(meets));
        self.hidden.push(name.clone());
        Term::field(&name, None)
    }

    /// Whether an aggregate has a value of no row too: a count.
    // unproved(pending #5244): the rows of a window have no lemma in SPL's proof yet
    pub(super) fn always(&self, name: &str) -> bool {
        let says = |a: &Aggregate, key: &str, of: &[&str]| {
            matches!(
                crate::form::under(a.draft(), key).map(|j| &j.kind),
                Some(opentide_mir::Kind::Str(s)) if of.contains(&s.as_str())
            )
        };
        (self.all.iter())
            .any(|a| says(a, "name", &[name]) && says(a, "agg", &["count", "distinct"]))
    }

    /// What has its value where it has one, and else what the field had: Splunk writes no nothing
    /// over a field.
    // unproved(pending #5244): the rows of a window have no lemma in SPL's proof yet
    pub(super) fn keep_old(&mut self, name: &str, old: Term, was: Column) {
        let new = if let Some(at) = self.after.iter().position(|(n, _)| n == name) {
            self.after.remove(at).1
        } else {
            let hidden = format!("$a{}", self.hidden.len());
            let at = (self.all.iter()).position(|a| {
                matches!(
                    crate::form::under(a.draft(), "name").map(|j| &j.kind),
                    Some(opentide_mir::Kind::Str(n)) if n == name
                )
            });
            let Some(at) = at else {
                return;
            };
            let agg = self.all.remove(at).with("name", hidden.as_str());
            self.all.insert(at, agg);
            self.hidden.push(hidden.clone());
            Term::field(&hidden, None)
        };
        let new = Term::call("coalesce", vec![new, old]);
        self.after.push((name.to_owned(), new));
        for (n, column) in &mut self.columns {
            if n == name {
                if column.kind != was.kind {
                    column.kind = Kind::Text;
                }
                column.list |= was.list;
            }
        }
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
    // unproved(pending #5244)
    fn over(&self, agg: Aggregate) -> Aggregate {
        match &self.test {
            Some(test) => agg.only(test.again()),
            None => agg,
        }
    }
}

/// `p95`, `perc99.9`, `exactperc50`: the function and the number in its name.
// unproved(pending #5244)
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
// unproved(pending #5244)
fn same(item: &Item) -> String {
    let Some((word, of)) = &item.same else {
        return String::new();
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

/// A number that is written in decimals, with the blanks beside it: what it has after the point, with
/// the blanks that follow, and its power where that has no plus and nothing but spaces and tabs behind
/// it.
const DECIMAL: &str = r"^[\t-\r ]*[+-]?(?:\d+|(?=\.\d))(?:\.(\d*[\t-\r ]*))?(?:[eE](?:\+\d+|(-?\d+)[\t ]*\z|-?\d+))?[\t-\r ]*\z";

/// Whether one of some values is a number that `median` takes for one with a fraction: it has more
/// places after the point than its power moves it by. Splunk passes over a power with a plus, and one
/// with a line feed, a carriage return, a vertical tab or a form feed behind it, counts
/// a blank behind the digits as one of them, and asks this of a number with a blank beside it too,
/// which is not among those that the median is of.
///
/// Measured on Splunk 10.6.1, of some 180 texts: `1e1`, `2.`, `1.0e1`, `.5e1`, `1.00e2` and ` 1` are
/// whole, and `2.0`, `20e-1`, `1.00e1`, `1.0e+1`, ` 1.5` and `1. ` are not. A number that is too large
/// for a double is none: `1.5e+400`.
// unproved(pending #5244): it goes by a pattern.
fn fractional(of: Term) -> Predicate {
    let part = |group: u32| {
        let text = Term::call("cast", vec![Term::element("it")]).with("to", "string");
        Term::call("capture", vec![text])
            .with("pattern", DECIMAL)
            .with("dialect", Dialect::Pcre)
            .with("case", Case::Exact)
            .with("group", group)
    };
    let places = Term::call("length", vec![part(1)]).with("unit", TextUnit::Char);
    let places = Term::call("coalesce", vec![places, whole(0)]);
    let power = Term::call("coalesce", vec![number(part(2)), whole(0)]);
    let counts = Predicate::present(number(one_amount(Term::element("it"))));
    Predicate::some(
        of,
        "it",
        Predicate::all(vec![is(places, Op::Gt, power), counts]),
    )
}

impl Lowering<'_> {
    /// The aggregates of a stage; `None` where one of them has no lowering, so
    /// that the stage is a box.
    // unproved(pending #5244)
    pub(super) fn aggregates(
        &mut self,
        items: &[Item],
        table: &Table,
        last_rows: bool,
    ) -> Option<Aggregates> {
        let mut made = Aggregates {
            last_rows,
            ..Aggregates::default()
        };
        let mut later: Vec<String> = items.iter().rev().map(same).collect();
        for item in items {
            // One function of one field, written twice, has only its last
            // column. What has no function, such as a macro, is none twice.
            if later
                .pop()
                .is_some_and(|of| !of.is_empty() && later.contains(&of))
            {
                self.session.leave_out(
                    item.at.span,
                    "the same function is asked for again, which replaces it",
                );
                continue;
            }
            let asks = item.asks.as_ref()?;
            if last_rows && self.changes_place(asks, table) {
                self.guess(item.at.span);
            }
            self.aggregate(asks, table, &mut made)?;
        }
        (!made.columns.is_empty()).then_some(made)
    }

    /// Whether an aggregate of the last so many rows copies one value of a field that may have
    /// several: which one changes once a row has left the window.
    // unproved(pending #5244): the rows of a window have no lemma in SPL's proof yet
    fn changes_place(&self, asks: &Aggregation, table: &Table) -> bool {
        let copies = matches!(
            asks.function.to_lowercase().as_str(),
            "first" | "earliest" | "latest"
        );
        copies && matches!(&asks.of, Some(Reads::Name(_, name)) if self.field(name, table).list)
    }

    // unproved(pending #5244)
    fn aggregate(
        &mut self,
        asks: &Aggregation,
        table: &Table,
        made: &mut Aggregates,
    ) -> Option<()> {
        let written = &asks.function;
        let name = match (&asks.alias, &asks.of) {
            (Some(alias), _) => alias.clone(),
            (None, None) => written.clone(),
            (None, Some(Reads::Name(_, of) | Reads::Call { text: of, .. })) => {
                format!("{written}({of})")
            }
            // Nothing else is read, whatever the column is called.
            (None, Some(Reads::Other)) => return None,
        };
        if made.columns.iter().any(|(n, _)| *n == name) {
            return None;
        }
        let function = written.to_lowercase();
        let read = match &asks.of {
            None => Read {
                of: None,
                test: None,
            },
            Some(Reads::Call { word, inner, .. }) => {
                let inner = inner.as_ref()?;
                if word != "eval" {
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
            Some(Reads::Name(at, name)) => {
                let mut of = self.field(name, table);
                of.term = of.term.at(at.span, &at.via);
                Read {
                    of: Some(of),
                    test: None,
                }
            }
            Some(Reads::Other) => return None,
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

    // unproved(pending #5244)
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
        let value = || amounts(of.plain(), of.kind);
        // A percentile is of the numbers that have no blank before or after them (measured: `avg`
        // counts ` 9`, and `perc50` and `median` do not).
        let exact = || match of.kind {
            Kind::Num | Kind::Time => of.plain(),
            _ => numbers(of.plain()),
        };
        let time = of.kind == Kind::Time;
        // Of the last so many rows it is the value at a place.
        let word = match word {
            "p" | "perc" if made.last_rows => "exactperc",
            word => word,
        };
        match word {
            "dc" | "distinct_count" => put(made, each(Agg::Distinct(super::counted::texts(of)))),
            "estdc" => put(
                made,
                each(Agg::Distinct(super::counted::texts(of))).estimate(None),
            ),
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
                // Exact of at most 100 numbers (measured: of the squares of 1 to 101 it is off). Texts
                // that are no number are not among them: of 10 numbers and 4,990 texts it is exact.
                let agg = each(Agg::Percentile(exact(), p?, Choice::of(Method::Linear)));
                put(made, agg.estimate(Some(("exact_up_to", int(100)))));
            }
            "median" => {
                // Of whole numbers it is a whole number too, a half upwards.
                let half = Term::constant(Constant::Real(0.5));
                let middle = Agg::Percentile(exact(), int(50), Choice::of(Method::Linear));
                let middle = made.hide(middle, read);
                each_of(made, 1);
                let up = Term::call("floor", vec![Term::call("add", vec![middle.again(), half])]);
                // From 2^53 a double is a whole number, and one may be too large for an `int`.
                let small = Predicate::all(vec![
                    is(middle.again(), Op::Lt, whole(LEAST_LONG)),
                    is(middle.again(), Op::Gt, whole(-LEAST_LONG)),
                ]);
                let up = Term::choose(vec![(small, up)], Some(middle.again()));
                let of = if of.whole {
                    up
                } else if of.types.only_field() {
                    let rows = made.hide_rows(fractional(of.plain()));
                    let none = is(rows, Op::Eq(None), whole(0));
                    Term::choose(vec![(none, up)], Some(middle))
                } else {
                    return None;
                };
                made.after.push((name.to_owned(), of));
            }
            "exactperc" => {
                let all = made.hide(Agg::List(numbers(value())), read);
                each_of(made, 1);
                let size = Term::call("size", vec![all.again()]);
                // `n * p / 100` in doubles, from the left (measured: of 100 values `exactperc29` is at
                // the place 29, and 0.29 * 100 is less than that as a double).
                let times = Term::call("multiply", vec![size, Term::from_json(constant(p?))]);
                let at = Term::call("divide", vec![times, whole(100)]).with("result", "real");
                let at = Term::call("floor", vec![at]);
                let sorted = Term::call("list_sort", vec![all]);
                let of = Term::call("get", vec![sorted, at]);
                made.after.push((name.to_owned(), of));
            }
            "values" => {
                let term = super::counted::texts(of);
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
                    each(Agg::List(of.plain()))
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
                    Choice::of(super::table::ordered(vec![(table.time()?, false)]))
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
    // unproved(pending #5244)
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
                let least = made.hide(agg(numbers(amounts(of.term.again(), of.kind))), read);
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
// unproved(pending #5244)
fn each_of(made: &mut Aggregates, last: usize) {
    let from = made.all.len().saturating_sub(last);
    let changed: Vec<Aggregate> = made
        .all
        .drain(from..)
        .map(|a| a.with("elements", "each"))
        .collect();
    made.all.extend(changed);
}
