//! `group` and `top`, and the aggregates they take.
//!
//! Verus: out of scope (rule 4): driven from `rowan` trees

use opentide_core::ByteSpan;
use opentide_mir::Kind as Is;
use opentide_parse::ast::AstNode;
use opentide_s1ql::ast;

use crate::form::{
    Agg, Aggregate, Choice, Constant, From, Json, Keys, Limit, Op, Order, Predicate, Term, Why,
    int, under,
};
use crate::words::{Dir, ListKey, MissingKey, OfOne, OnEmpty, Over, PastGroups, Truth};

use super::call::{Called, called, summed};
use super::expr::{Kind, Lower, spanned, strip};
use super::literal::{Lit, literal};
use super::pipeline::Table;

/// The most rows a `group` keeps where no `nolimit` raises it.
const MOST_GROUPS: u32 = 100_000;

/// The aggregates of the `group` whose values are being lowered.
#[derive(Default)]
pub(super) struct Grouping {
    pub aggs: Vec<Aggregate>,
    /// The column of the aggregate that a whole assignment is.
    pub direct: Option<String>,
    made: usize,
}

impl Grouping {
    /// A column that only a term made of it reads.
    fn part(&mut self) -> String {
        self.direct = None;
        self.name()
    }

    fn name(&mut self) -> String {
        self.direct.take().unwrap_or_else(|| {
            self.made += 1;
            format!("$agg{}", self.made)
        })
    }
}

/// One aggregate over the rows of a `group` that meet every condition.
fn over(name: &str, of: Agg, conditions: Vec<Predicate>) -> Aggregate {
    let made = summed(name, of);
    let mut conditions = conditions;
    match conditions.len() {
        0 => made,
        1 => match conditions.pop() {
            Some(one) => made.only(one),
            None => made,
        },
        _ => made.only(Predicate::all(conditions)),
    }
}

/// The percentile that `p50`, `p999` and their like name.
fn percentile(name: &str) -> Option<Json> {
    Some(match name {
        "median" | "p50" => int(50),
        "p10" => int(10),
        "p90" => int(90),
        "p95" => int(95),
        "p99" => int(99),
        "p999" => Json {
            at: 0,
            kind: Is::Real(99.9_f64.to_bits()),
        },
        _ => return None,
    })
}

impl Lower<'_> {
    /// An aggregate call in a `group`: the column that holds what it gives.
    pub(super) fn aggregate(&mut self, call: &Called, at: ByteSpan) -> Term {
        let Some(mut grouping) = self.grouping.take() else {
            return self.box_term(&call.name, Why::Unsupported, at);
        };
        // A quoted number stays a text inside an aggregate.
        let strict = std::mem::replace(&mut self.strict, true);
        let made = self.aggregate_term(&mut grouping, call, at);
        self.strict = strict;
        self.grouping = Some(grouping);
        match made {
            Some(made) => self.term_at(made, at),
            None => self.box_term(&call.name, Why::Unsupported, at),
        }
    }

    /// An argument as a condition of the rows an aggregate counts.
    fn condition(&mut self, of: &ast::Expr) -> Predicate {
        let of = strip(of.clone());
        let at = spanned(of.syntax());
        if super::expr::is_predicate(&of) {
            self.pred(&of, super::expr::Ctx::Value)
        } else {
            let value = self.value(&of);
            self.truthy(value, at)
        }
    }

    #[expect(clippy::too_many_lines, reason = "one arm for each aggregate")]
    fn aggregate_term(
        &mut self,
        grouping: &mut Grouping,
        call: &Called,
        at: ByteSpan,
    ) -> Option<Term> {
        if call.on.is_some() {
            return None;
        }
        let name = call.name.as_str();
        let mut conditions: Vec<Predicate> = Vec::new();
        for of in &call.wheres {
            conditions.push(self.condition(of));
        }
        let args = &call.args;
        // What an average, an extreme or a percentile reads, to say when it
        // reads nothing.
        let mut eligible = None;
        let made = match (name, args.len()) {
            ("count", 0) => Agg::Rows,
            ("count", 1) => {
                conditions.insert(0, self.condition(&args[0]));
                Agg::Rows
            }
            ("sum", 1) => Agg::Sum(self.value(&args[0])),
            ("avg" | "mean" | "average" | "min" | "max", 1) => {
                let of = self.value(&args[0]);
                eligible = Some(of.again());
                match name {
                    "min" => Agg::Min(of),
                    "max" => Agg::Max(of),
                    _ => Agg::Avg(of),
                }
            }
            ("pct", 2) => {
                let p = match strip(args[0].clone()) {
                    ast::Expr::Literal(lit) => match literal(&lit)? {
                        Lit::Int(p) if (0..=100).contains(&p) => int(p),
                        Lit::Real(p) if (0.0..=100.0).contains(&p) => Json {
                            at: 0,
                            kind: Is::Real(p.to_bits()),
                        },
                        _ => return None,
                    },
                    _ => return None,
                };
                let of = self.value(&args[1]);
                eligible = Some(of.again());
                Agg::Percentile(of, p, self.method())
            }
            ("median" | "p10" | "p50" | "p90" | "p95" | "p99" | "p999", 1) => {
                let p = percentile(name)?;
                let of = self.value(&args[0]);
                eligible = Some(of.again());
                Agg::Percentile(of, p, self.method())
            }
            ("stddev", 1) => {
                let of = self.value(&args[0]);
                eligible = Some(of.again());
                // What one value gives is set on the aggregate below.
                Agg::Stdev(of, Over::Sample, OfOne::Missing)
            }
            ("estimate_distinct", 1) => {
                return Some(self.distinct(grouping, &args[0], conditions, at));
            }
            ("array_agg" | "array_agg_distinct", 1 | 2) => {
                let most = match args.get(1) {
                    Some(of) => match strip(of.clone()) {
                        ast::Expr::Literal(lit) => match literal(&lit)? {
                            Lit::Int(most) if most > 0 => Some(u32::try_from(most).ok()?),
                            _ => return None,
                        },
                        _ => return None,
                    },
                    None => None,
                };
                let of = self.value(&args[0]);
                let of = if name == "array_agg" {
                    Agg::List(of)
                } else {
                    Agg::Set(of)
                };
                let column = grouping.name();
                let mut agg = over(&column, of, conditions);
                if let Some(most) = most {
                    agg = agg.with("max", most);
                }
                let agg = agg.at(self.session.place(at), self.session.via());
                grouping.aggs.push(agg);
                return Some(Term::field(&column, None));
            }
            ("any", 1) => Agg::Any(self.value(&args[0])),
            ("any_true" | "all_true", 1) => {
                let mut meets = self.condition(&args[0]);
                if name == "all_true" {
                    let settled = self.pred_at(Predicate::settle(meets), at);
                    meets = self.pred_at(Predicate::not(settled), at);
                }
                conditions.insert(0, meets);
                let column = grouping.part();
                self.push(grouping, over(&column, Agg::Rows, conditions), at);
                let zero = self.term_at(Term::constant(Constant::Int(0)), at);
                let count = self.term_at(Term::field(&column, None), at);
                let op = if name == "any_true" {
                    Op::Gt
                } else {
                    Op::Eq(None)
                };
                let test = Predicate::test(count, op, vec![zero], Truth::False);
                return Some(Term::bool(self.pred_at(test, at)));
            }
            ("first" | "last" | "newest" | "oldest", 1) => {
                return self.ends(grouping, name, &args[0], conditions, at);
            }
            ("min_by" | "max_by", 2) => {
                let of = self.value(&args[0]);
                let by = self.value(&args[1]);
                for value in [&of, &by] {
                    let present = Predicate::present(value.again());
                    conditions.push(self.pred_at(present, at));
                }
                let dir = if name == "min_by" {
                    Dir::Asc
                } else {
                    Dir::Desc
                };
                let order = self.order_of(&[(by, dir)]);
                Agg::First(of, Choice::of(order))
            }
            _ => return None,
        };
        let column = grouping.name();
        let kept: Vec<Predicate> = conditions.iter().map(Predicate::again).collect();
        let mut agg = over(&column, made, conditions);
        if name == "stddev" {
            let why = self.session.profile.unknown("one-value-stdev");
            agg = agg.with("one", Choice::open(&why, OfOne::Missing, OfOne::Zero));
        }
        self.push(grouping, agg, at);
        let read = Term::field(&column, None);
        match eligible {
            Some(of) if super::expr::size(of.draft()) <= super::expr::MOST_COPIED => {
                Some(self.or_nan(grouping, read, of, kept, at))
            }
            Some(_) => None,
            None => Some(read),
        }
    }

    /// `NaN` where no row has a value: what these aggregates give then.
    fn or_nan(
        &mut self,
        grouping: &mut Grouping,
        given: Term,
        of: Term,
        conditions: Vec<Predicate>,
        at: ByteSpan,
    ) -> Term {
        let column = grouping.part();
        self.push(grouping, over(&column, Agg::Count(of), conditions), at);
        let zero = self.term_at(Term::constant(Constant::Int(0)), at);
        let count = self.term_at(Term::field(&column, None), at);
        let none = Predicate::test(count, Op::Eq(None), vec![zero], Truth::False);
        let none = self.pred_at(none, at);
        let nan = self.term_at(Term::text("NaN"), at);
        let given = self.term_at(given, at);
        Term::choose(vec![(none, nan)], Some(given))
    }

    fn push(&mut self, grouping: &mut Grouping, agg: Aggregate, at: ByteSpan) {
        grouping
            .aggs
            .push(agg.at(self.session.place(at), self.session.via()));
    }

    /// No page says how a percentile between two values is taken.
    fn method(&self) -> Choice<crate::words::Method> {
        let why = self.session.profile.unknown("percentile-method");
        Choice::open(
            &why,
            crate::words::Method::Nearest,
            crate::words::Method::Linear,
        )
    }

    /// `estimate_distinct`: the different values, a null being one of them.
    fn distinct(
        &mut self,
        grouping: &mut Grouping,
        of: &ast::Expr,
        conditions: Vec<Predicate>,
        at: ByteSpan,
    ) -> Term {
        let value = self.value(of);
        let column = grouping.part();
        let absent = column.clone() + "n";
        let present = self.pred_at(Predicate::present(value.again()), at);
        let present = self.pred_at(Predicate::settle(present), at);
        let mut without: Vec<Predicate> = conditions.iter().map(Predicate::again).collect();
        without.push(self.pred_at(Predicate::not(present), at));
        let distinct = over(&column, Agg::Distinct(value), conditions).estimate(Some((
            "typical",
            Json {
                at: 0,
                kind: Is::Real(1.3_f64.to_bits()),
            },
        )));
        self.push(grouping, distinct, at);
        self.push(grouping, over(&absent, Agg::Rows, without), at);
        let zero = self.term_at(Term::constant(Constant::Int(0)), at);
        let one = self.term_at(Term::constant(Constant::Int(1)), at);
        let count = self.term_at(Term::field(&absent, None), at);
        let some = Predicate::test(count, Op::Gt, vec![zero.again()], Truth::False);
        let some = self.pred_at(some, at);
        let null = self.term_at(Term::choose(vec![(some, one)], Some(zero)), at);
        let values = self.term_at(Term::field(&column, None), at);
        Term::call("add", vec![values, null])
    }

    /// `first` and `last` in the order of a `sort` before, `newest` and
    /// `oldest` by the events' time.
    fn ends(
        &mut self,
        grouping: &mut Grouping,
        name: &str,
        of: &ast::Expr,
        conditions: Vec<Predicate>,
        at: ByteSpan,
    ) -> Option<Term> {
        let order = if matches!(name, "first" | "last") {
            if self.scope.order.is_empty() || !self.scope.sorted {
                return Some(self.box_term(name, Why::Closed, at));
            }
            self.order()
        } else {
            // They read the events' time, which a table no longer has.
            if self.scope.capped {
                return Some(self.box_term(name, Why::Closed, at));
            }
            let time = self.term_at(Term::field("$time", None), at);
            self.order_of(&[(time, Dir::Asc)])
        };
        let value = self.value(of);
        let made = if matches!(name, "first" | "oldest") {
            Agg::First(value, Choice::of(order))
        } else {
            Agg::Last(value, Choice::of(order))
        };
        let column = grouping.name();
        // No page says whether a null is a first or last value.
        let why = self.session.profile.unknown("null-as-end");
        let agg =
            over(&column, made, conditions).with("skip_missing", Choice::open(&why, true, false));
        self.push(grouping, agg, at);
        Some(Term::field(&column, None))
    }

    /// `group a, b by c, d`.
    pub(super) fn group(&mut self, table: Table, of: &ast::GroupStage, at: ByteSpan) -> Table {
        let mut keys = Vec::new();
        let mut kinds = Vec::new();
        let mut names = Vec::new();
        let mut listed = false;
        for one in of.by_clause().into_iter().flat_map(|by| by.assignments()) {
            let name = self.assigned_name(&one);
            let Some(value) = one.value() else { continue };
            kinds.push((name.clone(), self.kind_of(&value)));
            names.push(name.clone());
            listed |= self.reads_elements(&value);
            keys.push((name, self.value(&value)));
        }
        let mut grouping = Grouping::default();
        let mut after = Vec::new();
        for one in of.assignments() {
            let name = self.assigned_name(&one);
            let Some(value) = one.value().map(strip) else {
                continue;
            };
            let kind = match &value {
                ast::Expr::Call(call) => match called(call).name.as_str() {
                    "count" | "sum" | "avg" | "mean" | "average" | "median" | "pct" | "p10"
                    | "p50" | "p90" | "p95" | "p99" | "p999" | "stddev" | "estimate_distinct" => {
                        Some(Kind::Number)
                    }
                    "array_agg" | "array_agg_distinct" => Some(Kind::List),
                    "any_true" | "all_true" => Some(Kind::Bool),
                    "min" | "max" | "any" | "first" | "last" | "newest" | "oldest" => call
                        .arg_list()
                        .and_then(|list| list.exprs().next())
                        .and_then(|arg| self.kind_of(&arg)),
                    _ => None,
                },
                _ => self.kind_of(&value),
            };
            kinds.push((name.clone(), kind));
            names.push(name.clone());
            grouping.direct = matches!(value, ast::Expr::Call(_)).then(|| name.clone());
            self.grouping = Some(grouping);
            let made = self.value(&value);
            grouping = self.grouping.take().unwrap_or_default();
            grouping.direct = None;
            let is_column = matches!(
                under(made.draft(), "field").map(|f| &f.kind),
                Some(Is::Str(field)) if *field == name
            );
            if !is_column {
                after.push((name, made));
            }
        }
        let by: Vec<String> = keys.iter().map(|(name, _)| name.clone()).collect();
        let grouped = !keys.is_empty();
        let keys = self.group_keys(keys, listed);
        let mut plan = table.plan.group(
            keys,
            grouping.aggs,
            // Measured: no rows give no row.
            OnEmpty::None,
        );
        if grouped && !self.nolimit {
            plan = plan.at_most(Limit::by(From::Default, MOST_GROUPS), PastGroups::Partial);
        }
        plan = plan.at(self.session.place(at), self.session.via());
        if !after.is_empty() {
            plan = plan
                .map(after)
                .at(self.session.place(at), self.session.via());
        }
        self.new_table(kinds);
        self.scope.nulls = true;
        self.scope.capped = true;
        // Without a `sort` after it, the rows are in the order of the keys.
        for name in &by {
            let kind = self.scope.kinds.get(name).copied();
            let term = self.term_at(Term::field(name, None), at);
            let term = self.sort_term(term, kind, at);
            self.scope.order.push((term, Dir::Asc));
        }
        Table {
            plan,
            columns: Some(names),
        }
    }

    /// `top K score by f`: the K groups with the greatest score, and their
    /// rank.
    pub(super) fn top(&mut self, table: Table, of: &ast::TopStage, at: ByteSpan) -> Table {
        let number = of
            .number_token()
            .and_then(|token| token.text().replace('_', "").parse::<u32>().ok())
            .filter(|n| *n > 0);
        let mut scores = of.assignments();
        let (score, more) = (scores.next(), scores.next());
        let scoring = score.as_ref().and_then(ast::Assignment::value).map(strip);
        let call = match &scoring {
            Some(ast::Expr::Call(call)) => Some(called(call)),
            _ => None,
        };
        let (Some(number), Some(score), Some(call), None) = (number, score, call, more) else {
            return self.boxed_stage(table, "top", Why::Unsupported, at);
        };
        if !matches!(call.name.as_str(), "count" | "sum" | "min" | "max") {
            return self.boxed_stage(table, "top", Why::Closed, at);
        }
        let estimated = matches!(call.name.as_str(), "count" | "sum");
        let mut column = self.assigned_name(&score);
        if estimated {
            column.push_str(" (estimated)");
        }
        let mut keys = Vec::new();
        let mut kinds = vec![
            (column.clone(), Some(Kind::Number)),
            ("rank".to_owned(), Some(Kind::Number)),
        ];
        let mut names = Vec::new();
        let mut listed = false;
        for one in of.by_clause().into_iter().flat_map(|by| by.assignments()) {
            let name = self.assigned_name(&one);
            let Some(value) = one.value() else { continue };
            kinds.push((name.clone(), self.kind_of(&value)));
            names.push(name.clone());
            listed |= self.reads_elements(&value);
            keys.push((name, self.value(&value)));
        }
        self.grouping = Some(Grouping {
            direct: Some(column.clone()),
            ..Grouping::default()
        });
        let below = scoring.map_or(at, |of| spanned(of.syntax()));
        let _ = self.aggregate(&call, below);
        let grouping = self.grouping.take().unwrap_or_default();
        let aggs = grouping
            .aggs
            .into_iter()
            .map(|agg| if estimated { agg.estimate(None) } else { agg })
            .collect();
        let keys = self.group_keys(keys, listed);
        let mut plan = table.plan.group(keys, aggs, OnEmpty::None);
        if !self.nolimit {
            plan = plan.at_most(Limit::by(From::Default, MOST_GROUPS), PastGroups::Partial);
        }
        plan = plan.at(self.session.place(at), self.session.via());
        self.new_table(kinds);
        self.scope.nulls = true;
        self.scope.capped = true;
        let by = self.term_at(Term::field(&column, None), at);
        self.scope.order = vec![(by, Dir::Desc)];
        self.scope.sorted = true;
        let order = self.order();
        plan = plan
            .keep(Limit::stated(number), Keys::None, order)
            .at(self.session.place(at), self.session.via());
        let rank = Aggregate::new("rank", Agg::RowNumber);
        let order = self.order();
        plan = plan
            .window(Keys::None, order, crate::form::Frame::All, vec![rank])
            .at(self.session.place(at), self.session.via());
        names.push(column);
        names.push("rank".to_owned());
        Table {
            plan,
            columns: Some(names),
        }
    }

    /// Whether a key reads the elements of a list: `resources[*].name`.
    fn reads_elements(&self, of: &ast::Expr) -> bool {
        self.text_of(spanned(of.syntax())).contains("[*]")
    }

    /// The keys of a `group`. A null is a key of its own. No page says what
    /// the several values of a field do.
    fn group_keys(&self, keys: Vec<(String, Term)>, listed: bool) -> Keys<(String, Term)> {
        if keys.is_empty() {
            return Keys::None;
        }
        let list = if listed {
            let why = self.session.profile.unknown("list-key");
            Choice::open(&why, ListKey::Whole, ListKey::Each)
        } else {
            ListKey::Whole.into()
        };
        Keys::By(keys, MissingKey::Same.into(), Some(list))
    }

    /// An order over keys, a null's place in it being open.
    pub(super) fn order_of(&self, keys: &[(Term, Dir)]) -> Order {
        let why = self.session.profile.unknown("null-order");
        Order(
            keys.iter()
                .map(|(by, dir)| {
                    let place =
                        Choice::open(&why, crate::words::Place::First, crate::words::Place::Last);
                    (by.again(), Choice::of(*dir), place)
                })
                .collect(),
        )
    }

    /// The order of the table as it stands.
    pub(super) fn order(&self) -> Order {
        self.order_of(&self.scope.order)
    }

    /// The columns a `group`, `top`, `columns`, `join` or `union` made are all
    /// there are, so nothing is the event's any more.
    pub(super) fn new_table(&mut self, kinds: Vec<(String, Option<Kind>)>) {
        self.scope.fresh = true;
        self.scope.defined.clear();
        self.scope.order.clear();
        self.scope.sorted = false;
        self.scope.kinds = kinds
            .into_iter()
            .filter_map(|(name, kind)| Some((name, kind?)))
            .collect();
    }
}
