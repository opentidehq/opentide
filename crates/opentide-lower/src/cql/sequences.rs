//! The functions that read events in an order: `accumulate()`,
//! `slidingWindow()`, `slidingTimeWindow()`, `neighbor()`, `partition()` and
//! `session()`.
//!
//! `$row` numbers the rows once, so that every later node breaks a tie the same
//! way. A partition or a session is a number too: how many rows up to this one
//! start a new one.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees

use opentide_core::ByteSpan;
use opentide_cql::ast;

use crate::form::{
    Agg, Aggregate, Constant, Duration, Frame, From, Json, Keys, Limit, Op, Order, Predicate, Term,
    int, list, object, text as text_of,
};
use crate::words::{Dir, MissingKey, Place, Truth};

use super::args::{Arg, Call};
use super::stats::Folds;
use super::text;
use super::{Columns, DEPTH, Flow, Lowerer};

/// These functions.
const SEQUENCES: [&str; 6] = [
    "accumulate",
    "neighbor",
    "partition",
    "session",
    "slidingTimeWindow",
    "slidingWindow",
];

/// The most events a window or a neighbour reaches over.
const REACH: u32 = 10_000;

/// The longest pause inside a session unless told, in seconds.
const PAUSE: i64 = 15 * 60;

/// Which rows a window reads: so many before the row, and whether the row.
struct Reads {
    before: Option<i64>,
    current: bool,
    /// How long before the row, by a time.
    span: Option<(Duration, Term)>,
}

impl Reads {
    fn frame(self) -> Json {
        let last = if self.current { 0 } else { -1 };
        let first = self.before.map_or_else(
            || Json {
                at: 0,
                kind: opentide_mir::Kind::Null,
            },
            int,
        );
        let mut members = vec![("rows", list(vec![first, int(last)]))];
        if let Some((span, of)) = self.span {
            let from = text_of(&Duration(-span.0).text());
            members.push(("span", list(vec![from, text_of("0s")])));
            members.push(("of", crate::form::copy(of.draft())));
            // The vendor's sample leaves out an event as old as the span.
            members.push(("edges", text_of("(]")));
        }
        object(members)
    }
}

/// The call of one of these functions, where an argument is one.
fn sequence(query: &str, arg: &Arg) -> Option<Call> {
    let Some(ast::Expr::FunctionCall(call)) = &arg.expr else {
        return None;
    };
    let call = Call::read(query, call);
    SEQUENCES.contains(&call.name.as_str()).then_some(call)
}

impl Lowerer<'_> {
    /// One of these functions as a stage.
    pub(super) fn sequence_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        if !self.in_sequence(call, Vec::new(), flow, at) {
            self.box_call(call, flow, at);
        }
    }

    /// One of them inside `groupBy()`, where each group is a sequence. Whether
    /// it is that.
    pub(super) fn grouped_sequence(
        &mut self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
        limit: Limit<u32>,
    ) -> bool {
        let of = call.get("function").and_then(|f| sequence(self.query, f));
        let keys: Option<Vec<String>> = call
            .all("field")
            .iter()
            .map(|a| a.literal(self.query))
            .collect();
        let (Some(of), Some(keys)) = (of, keys.filter(|k| !k.is_empty())) else {
            return false;
        };
        let done = self.in_sequence(&of, keys, flow, at);
        if done {
            // The groups are not the rows here, so no node can count them.
            self.s.bound(
                "groups",
                limit,
                "groupBy() keeps so many groups, and gives a part of them past it",
            );
        }
        done
    }

    /// The function over the rows in the order they are in, for each value of
    /// the keys. A flow it cannot lower stays as it was.
    fn in_sequence(
        &mut self,
        call: &Call,
        keys: Vec<String>,
        flow: &mut Flow,
        at: ByteSpan,
    ) -> bool {
        // An aggregate gives the rows their order; `session()` has its own.
        let timed = !flow.cols.changed && !flow.cols.no_time;
        let order = if call.name == "session" {
            if !timed || flow.cols.made.contains("@timestamp") {
                return false;
            }
            let time = self.at(Term::field("$time", None), at);
            Order(vec![(time, Dir::Asc.into(), Place::Last.into())])
        } else if flow.aggregated {
            self.order_of(flow, at, false)
        } else {
            return false;
        };
        let before = (flow.plan.again(), flow.cols.clone(), flow.aggregated);
        let number = self.at(Aggregate::new("$row", Agg::RowNumber), at);
        self.node(flow, at, |plan| {
            plan.window(Keys::None, order, Frame::All, vec![number])
        });
        let done = self.sequenced(call, keys, flow, at).is_some();
        if done {
            flow.aggregated = true;
        } else {
            (flow.plan, flow.cols, flow.aggregated) = before;
        }
        done
    }

    fn sequenced(
        &mut self,
        call: &Call,
        mut keys: Vec<String>,
        flow: &mut Flow,
        at: ByteSpan,
    ) -> Option<()> {
        if self.depth >= DEPTH / 4 {
            return None;
        }
        let known: &[&str] = match call.name.as_str() {
            "accumulate" => &["function", "current"],
            "slidingWindow" => &["function", "current", "events"],
            "slidingTimeWindow" => &["function", "current", "span", "timestampfield"],
            "neighbor" => return self.neighbor(call, &keys, flow, at),
            "partition" => &["function", "condition", "split"],
            _ => &["function", "maxpause"],
        };
        if !call.only(known) {
            return None;
        }
        if known.contains(&"current") {
            return self.running(call, &keys, flow, at);
        }

        let run = format!("$run{}", keys.len());
        let (starts, last) = if call.name == "partition" {
            let starts = self.partition_starts(call, &flow.cols)?;
            // After the event, the next one starts the new partition.
            let last = match call.literal(self.query, "split").as_deref() {
                None if call.get("split").is_none() => 0,
                Some("before") => 0,
                Some("after") => -1,
                _ => return None,
            };
            (starts, last)
        } else {
            (self.session_starts(call, &keys, flow, at)?, 0)
        };
        let count = Aggregate::new(&format!("${run}"), Agg::Rows).only(starts);
        let count = self.at(count, at);
        self.over(flow, &keys, Frame::Rows(None, Some(last)), vec![count], at);
        keys.push(run.clone());

        let function = call.get("function").cloned();
        if let Some(inner) = function.as_ref().and_then(|f| sequence(self.query, f)) {
            if inner.name == "session" {
                return None;
            }
            self.depth += 1;
            let done = self.sequenced(&inner, keys, flow, at);
            self.depth -= 1;
            return done;
        }
        let mut folds = Folds::default();
        match &function {
            Some(function) => self.folded(function, &flow.cols, &mut folds)?,
            None if call.name == "session" => {
                let count = self.at(Aggregate::new("_count", Agg::Rows), at);
                folds.counted("_count", count);
            }
            None => return None,
        }
        self.grouped(flow, at, keys, None, folds);
        flow.cols.made.remove(&run);
        self.node(flow, at, |plan| plan.without(vec![run]));
        Some(())
    }

    /// Aggregates over rows of the same keys, in the order of `$row`.
    fn over(
        &self,
        flow: &mut Flow,
        keys: &[String],
        frame: Frame,
        aggs: Vec<Aggregate>,
        at: ByteSpan,
    ) {
        let by = keys
            .iter()
            .map(|key| self.read(key, &flow.cols, at).0)
            .collect();
        let row = self.at(Term::field("$row", None), at);
        let order = Order(vec![(row, Dir::Asc.into(), Place::Last.into())]);
        self.node(flow, at, |plan| {
            plan.window(Keys::by(by, MissingKey::Same), order, frame, aggs)
        });
    }

    /// `accumulate()` and the sliding windows: each row with the aggregates of
    /// the rows up to it.
    fn running(
        &mut self,
        call: &Call,
        keys: &[String],
        flow: &mut Flow,
        at: ByteSpan,
    ) -> Option<()> {
        let current = match call.literal(self.query, "current").as_deref() {
            None if call.get("current").is_none() => true,
            Some("include") => true,
            Some("exclude") => false,
            _ => return None,
        };
        let function = call.get("function")?;
        // The vendor shows what a window without an event gives for `sum()`.
        let counts = |call: &Call| matches!(call.name.as_str(), "count" | "sum");
        let each = function.elements();
        let plain = each.iter().all(|f| match &f.expr {
            Some(ast::Expr::FunctionCall(c)) => counts(&Call::read(self.query, c)),
            _ => false,
        });
        if !current && !plain {
            return None;
        }
        let before = match call.get("events") {
            Some(events) => {
                let events: i64 = events.literal(self.query)?.parse().ok()?;
                if !(1..=i64::from(REACH)).contains(&events) {
                    return None;
                }
                Some(if current { 1 - events } else { -events })
            }
            None if call.name == "slidingWindow" => return None,
            None => None,
        };
        let span = if call.name == "slidingTimeWindow" {
            Some(self.time_span(call, flow, at)?)
        } else {
            None
        };
        let mut folds = Folds::default();
        self.folded(function, &flow.cols, &mut folds)?;
        let frame = Reads {
            before,
            current,
            span,
        };
        let (aggs, after, scratch) = (folds.aggs, folds.after, folds.scratch);
        self.over(flow, keys, Frame::All, aggs, at);
        flow.then(|plan| plan.with("frame", frame.frame()));
        if !after.is_empty() {
            self.node(flow, at, |plan| plan.map(after));
        }
        if !scratch.is_empty() {
            self.node(flow, at, |plan| plan.without(scratch));
        }
        for (name, number) in &folds.columns {
            flow.cols.set(name, *number);
        }
        flow.cols.lists.extend(folds.lists);
        flow.cols.present.extend(folds.always);
        // The groups come one after another, in an order no page says.
        if !keys.is_empty() {
            flow.cols.sorted.clear();
        }
        Some(())
    }

    /// The span of a `slidingTimeWindow()` and the time it is over.
    fn time_span(&mut self, call: &Call, flow: &Flow, at: ByteSpan) -> Option<(Duration, Term)> {
        let span = text::seconds(&call.literal(self.query, "span")?)?;
        let field = match call.get("timestampfield") {
            Some(field) => field.literal(self.query)?,
            None => "@timestamp".to_owned(),
        };
        // Rows that are not in the order of that time are an error.
        let sorted = flow.cols.sorted.first();
        if sorted.is_none_or(|key| key.column != field || key.descending) {
            return None;
        }
        let made = flow.cols.made.contains(&field);
        let time = if field == "@timestamp" && !made && !flow.cols.no_time {
            Term::field("$time", None)
        } else {
            let read = self.read(&field, &flow.cols, at).0;
            let number = self.at(Term::call("cast", vec![read]).with("to", "real"), at);
            Term::call("cast", vec![number])
                .with("to", "time")
                .with("unit", "1ms")
        };
        self.s.bound(
            "events in a time window",
            Limit::by(From::Engine, REACH),
            "A window of slidingTimeWindow() holds so many events at most",
        );
        Some((Duration::seconds(span), self.at(time, at)))
    }

    /// `neighbor()`: fields of the row so many before, or after.
    fn neighbor(
        &mut self,
        call: &Call,
        keys: &[String],
        flow: &mut Flow,
        at: ByteSpan,
    ) -> Option<()> {
        if !call.only(&["include", "distance", "prefix", "direction"]) {
            return None;
        }
        let distance: u32 = match call.get("distance") {
            None => 1,
            Some(n) => n.literal(self.query)?.parse().ok()?,
        };
        let back = match call.literal(self.query, "direction").as_deref() {
            None if call.get("direction").is_none() => true,
            Some("preceding") => true,
            Some("succeeding") => false,
            _ => return None,
        };
        let prefix = match call.get("prefix") {
            None => "_neighbor".to_owned(),
            Some(prefix) => prefix.literal(self.query)?,
        };
        if !(1..=REACH).contains(&distance) {
            return None;
        }
        let mut aggs = Vec::new();
        let mut columns = Vec::new();
        for field in call.all("include") {
            let name = field.literal(self.query)?;
            let (read, numeric) = self.read(&name, &flow.cols, at);
            let of = if back {
                Agg::Lag(read, distance)
            } else {
                Agg::Lead(read, distance)
            };
            let column = format!("{prefix}.{name}");
            aggs.push(self.at(Aggregate::new(&column, of), at));
            columns.push((column, numeric));
        }
        if aggs.is_empty() {
            return None;
        }
        self.over(flow, keys, Frame::All, aggs, at);
        for (name, numeric) in columns {
            flow.cols.set(&name, numeric);
        }
        if !keys.is_empty() {
            flow.cols.sorted.clear();
        }
        Some(())
    }

    /// Whether a row meets the condition of a `partition()`.
    fn partition_starts(&mut self, call: &Call, cols: &Columns) -> Option<Predicate> {
        let condition = call.get("condition")?.clone();
        match &condition.expr {
            Some(ast::Expr::Subquery(sub)) => {
                let tests = self.filters(&sub.pipeline()?, cols)?;
                let mut tests: Vec<Predicate> = tests.into_iter().map(|(t, _)| t).collect();
                Some(match tests.len() {
                    0 => return None,
                    1 => tests.remove(0),
                    _ => self.at(Predicate::all(tests), condition.at()),
                })
            }
            Some(ast::Expr::FunctionCall(test)) => {
                let test = Call::read(self.query, test);
                let cond = self.call_test(&test, cols)?;
                cond.extracts.is_empty().then_some(cond.test)
            }
            _ => None,
        }
    }

    /// Whether a row is further from the one before than a session's pause.
    fn session_starts(
        &mut self,
        call: &Call,
        keys: &[String],
        flow: &mut Flow,
        at: ByteSpan,
    ) -> Option<Predicate> {
        let pause = match call.get("maxpause") {
            None => None,
            Some(pause) => Some(text::seconds(&pause.literal(self.query)?)?),
        };
        let time = self.at(Term::field("$time", None), at);
        let before = self.at(Aggregate::new("$before", Agg::Lag(time.again(), 1)), at);
        self.over(flow, keys, Frame::All, vec![before], at);
        let before = self.at(Term::field("$before", None), at);
        let gap = self.at(Term::call("subtract", vec![time, before]), at);
        let longest = Constant::Duration(Duration::seconds(pause.unwrap_or(PAUSE)));
        let longest = self.at(Term::constant(longest), at);
        let over = Predicate::test(gap, Op::Gt, vec![longest], Truth::False);
        let over = match pause {
            None => over.from(From::Default),
            Some(_) => over,
        };
        Some(self.at(over, at))
    }
}
