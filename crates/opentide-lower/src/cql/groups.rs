//! The shapes of grouping that are more than one `group`: the events each group
//! keeps, a grouping beside the aggregates of an outer one, the row of the
//! values `top()` leaves out, and `sankey()`.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;

use crate::form::{Agg, Aggregate, Constant, Frame, Keys, Op, Order, Plan, Predicate, Term};
use crate::words::{Clash, Dir, JoinKind, MissingKey, OnEmpty, Place, Truth};

use crate::esql::value::stored;

use super::stats::Folds;
use super::{Columns, DEPTH, Flow, Lowerer};
use opentide_cql::reading::{Arg, Call, Kind};

/// The column that holds the place of a group, while `top()` tells the rest.
const PLACE: &str = "$row";

impl Lowerer<'_> {
    /// `groupBy()` with `head()` or `tail()` as its function: the events of
    /// each group that it keeps. Whether it is that.
    pub(super) fn grouped_ends(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let elements = call.get("function").map(Arg::elements);
        let Some([one]) = elements.as_deref() else {
            return false;
        };
        let Some(Kind::Call(inner)) = one.expr().map(|e| &e.is) else {
            return false;
        };
        let tail = inner.name == "tail";
        if !tail && inner.name != "head" {
            return false;
        }
        let keys: Option<Vec<String>> = call.all("field").iter().map(|a| a.literal()).collect();
        let (Some(keys), Some(groups), Some(rows), true) = (
            keys.filter(|k| !k.is_empty()),
            self.group_limit(call),
            self.rows(inner),
            call.only(&["field", "function", "limit"]) && inner.only(&["limit"]),
        ) else {
            return false;
        };
        let Some(order) = self.ends_order(flow, at, tail) else {
            return false;
        };
        let by = keys
            .iter()
            .map(|name| self.key(name, &flow.cols, at))
            .collect();
        self.node(flow, at, |plan| {
            plan.keep(rows, Keys::by(by, MissingKey::Same), order)
        });
        self.s.bound(
            "groups of groupBy()",
            groups,
            "groupBy() keeps this many groups; with head() or tail() in it the module says how many events of each it keeps, and not how many groups.",
        );
        flow.cols.unsorted();
        flow.aggregated = true;
        true
    }

    /// `groupBy()` whose list of functions has one `groupBy()` beside other
    /// aggregates: each row of the inner one has the columns of the outer
    /// group too. Whether it is that.
    pub(super) fn grouped_beside(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let elements = call.get("function").map(Arg::elements).unwrap_or_default();
        if elements.len() < 2
            || self.depth >= DEPTH / 2
            || !call.only(&["field", "function", "limit"])
        {
            return false;
        }
        let mut inner = None;
        let mut others = Vec::new();
        for one in &elements {
            let read = match one.expr().map(|e| &e.is) {
                Some(Kind::Call(of)) => Some(of),
                _ => None,
            };
            // `folded` refuses a function that gives several rows, a second
            // `groupBy()` among them.
            match read {
                Some(of) if of.name == "groupBy" && inner.is_none() => inner = Some(of),
                _ => others.push(one),
            }
        }
        let keys: Option<Vec<String>> = call.all("field").iter().map(|a| a.literal()).collect();
        let (Some(inner), Some(keys), Some(limit)) = (inner, keys, self.group_limit(call)) else {
            return false;
        };
        let mut folds = Folds::default();
        for one in others {
            if self.folded(one, &flow.cols, &mut folds).is_none() {
                return false;
            }
        }
        let mut both = keys.clone();
        let mut within = Folds::default();
        self.depth += 1;
        let each = self.grouping(inner, &flow.cols, &mut both, &mut within);
        self.depth -= 1;
        let Some(each) = each else {
            return false;
        };

        let name = self.name("events");
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        let input = self.s.plan(&name, input, true);
        let mut one = Flow::new(self.at(input.again(), at));
        one.cols = flow.cols.clone();
        self.grouped(&mut one, at, keys.clone(), Some(limit), folds);
        let mut many = Flow::new(self.at(input, at));
        many.cols = flow.cols.clone();
        self.grouped(&mut many, at, both, None, within);
        self.s.bound(
            "groups of a groupBy() in another",
            each,
            "A groupBy() in the functions of another keeps this many groups of each group of the outer one, which a node cannot say.",
        );

        let on = keys
            .iter()
            .map(|name| {
                let of = self.at(Term::field(&stored(name), None), at);
                (of.again(), of)
            })
            .collect();
        flow.plan = one.plan;
        let right = many.plan;
        self.node(flow, at, |plan| {
            let keys = Keys::by(on, MissingKey::Same);
            Plan::join(JoinKind::Left, plan, right, keys).clash(Clash::Right)
        });
        let mut cols = many.cols;
        for name in one.cols.made.list() {
            cols.set(name, one.cols.numbers.contains(name));
        }
        flow.cols = cols;
        flow.aggregated = true;
        true
    }

    /// The `rest` of a `top()`: the label of one more row, and the limit past
    /// which values are counted in it. `false`, its default, is no row;
    /// `None` where the call is not lowered, as nothing says what `true` or a
    /// row of sums would give.
    #[expect(
        clippy::option_option,
        reason = "not lowered, no row for the rest, and a row are three things"
    )]
    pub(super) fn top_label(
        &self,
        call: &Call,
        summed: bool,
        unless_told: u32,
    ) -> Option<Option<(String, u32)>> {
        let Some(rest) = call.get("rest") else {
            return Some(None);
        };
        let word = rest.literal()?;
        if word == "false" {
            return Some(None);
        }
        let most = match call.get("limit") {
            None => unless_told,
            Some(limit) => limit.literal()?.parse().ok()?,
        };
        (word != "true" && !summed).then_some(Some((word, most)))
    }

    /// The row `top()` adds for the values past its limit: it counts them
    /// all, and its field has the label.
    pub(super) fn top_rest(
        &mut self,
        flow: &mut Flow,
        at: ByteSpan,
        keys: &[String],
        (column, most): (&str, u32),
        label: &str,
    ) {
        let column = stored(column);
        let column = column.as_str();
        let greatest = self.at(Term::field(column, None), at);
        let order = Order(vec![(greatest, Dir::Desc.into(), Place::Last.into())]);
        let number = self.at(Aggregate::new(PLACE, Agg::RowNumber), at);
        self.node(flow, at, |plan| {
            plan.window(Keys::None, order, Frame::All, vec![number])
        });
        let name = self.name("grouped");
        let grouped = std::mem::replace(&mut flow.plan, Plan::named(""));
        let grouped = self.s.plan(&name, grouped, true);
        let past = |of: &Self, op: Op| {
            let place = of.at(Term::field(PLACE, None), at);
            let most = of.at(Term::constant(Constant::Int(most.into())), at);
            of.at(Predicate::test(place, op, vec![most], Truth::False), at)
        };
        let among = past(self, Op::Le);
        let beyond = past(self, Op::Gt);
        let mut top = Flow::new(self.at(grouped.again(), at));
        self.node(&mut top, at, |plan| plan.filter(among));
        self.node(&mut top, at, |plan| plan.without(vec![PLACE.to_owned()]));
        let mut rest = Flow::new(self.at(grouped, at));
        self.node(&mut rest, at, |plan| plan.filter(beyond));
        let count = self.at(Term::field(column, None), at);
        let sum = self.at(Aggregate::new(column, Agg::Sum(count)).estimate(None), at);
        self.node(&mut rest, at, |plan| {
            plan.group(Keys::None, vec![sum], OnEmpty::None)
        });
        // With one field it holds the label. No page says which of several, so one of
        // them holds it and the others are left out: which one is open.
        let unknown = self.profile.unknown("top_rest_key");
        let labels = keys
            .iter()
            .enumerate()
            .map(|(k, name)| {
                let value = if keys.len() == 1 {
                    self.at(Term::text(label), at)
                } else {
                    let choices = (0..keys.len())
                        .map(|held| {
                            let value = if held == k {
                                Term::text(label)
                            } else {
                                Term::constant(Constant::Missing)
                            };
                            self.at(value, at)
                        })
                        .collect();
                    self.at(Term::one_of(&unknown, choices), at)
                };
                (stored(name), value)
            })
            .collect();
        self.node(&mut rest, at, |plan| plan.map(labels));
        flow.plan = self.at(Plan::union(vec![top.plan, rest.plan]), at);
    }

    /// `sankey()`: a count, or another aggregate, for each pair of a source
    /// and a target.
    pub(super) fn sankey(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let source = call.literal("source");
        let target = call.literal("target");
        let (Some(source), Some(target), true) =
            (source, target, call.only(&["source", "target", "weight"]))
        else {
            return self.box_call(call, flow, at);
        };
        let mut folds = Folds::default();
        match call.get("weight") {
            None => {
                let count = self.at(Aggregate::new("_count", Agg::Rows), call.at);
                folds.counted("_count", count);
            }
            Some(weight) => {
                if self.folded(weight, &flow.cols, &mut folds).is_none() {
                    return self.box_call(call, flow, at);
                }
            }
        }
        let column = folds.one_column().map(str::to_owned);
        let (Some(column), true) = (column, source != target) else {
            return self.box_call(call, flow, at);
        };
        let there = [&source, &target]
            .map(|name| {
                let value = self.read(name, &flow.cols, at).0;
                self.at(Predicate::present(value), at)
            })
            .into_iter()
            .collect();
        let there = self.at(Predicate::all(there), at);
        let any = self.at(Predicate::literal(Truth::True), at);
        let passes = Predicate::open(&self.profile.unknown("sankey_missing"), there, any);
        let passes = self.at(passes, at);
        self.node(flow, at, |plan| plan.filter(passes));
        let keys = vec![source.clone(), target.clone()];
        self.grouped(flow, at, keys, None, folds);
        let set = [
            ("source", source.as_str()),
            ("target", target.as_str()),
            ("weight", column.as_str()),
        ]
        .map(|(new, old)| (new.to_owned(), self.at(Term::field(&stored(old), None), at)))
        .into_iter()
        .collect();
        self.node(flow, at, |plan| plan.project(set, Vec::new()));
        flow.cols = Columns {
            changed: true,
            no_time: true,
            ..Columns::default()
        };
        flow.cols.set("source", false);
        flow.cols.set("target", false);
        flow.cols.set("weight", true);
    }
}
