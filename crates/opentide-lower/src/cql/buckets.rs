//! `bucket()` and `timeChart()`: a grouping by spans of time.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees

use opentide_core::ByteSpan;

use crate::form::{
    Agg, Aggregate, Constant, Duration, Fill, From, Limit, Plan, Predicate, Term, Unknown,
    Value as _,
};
use crate::words::{OnEmpty, Truth};

use super::args::Call;
use super::stats::{Folds, GROUPS};
use super::text;
use super::{Flow, Lowerer};

/// The series there are unless told.
const SERIES: u32 = 10;

/// A day, in seconds.
const DAY: i64 = 86_400;

/// The clocks of the world are whole quarters of an hour apart.
const QUARTER: i64 = 900;

/// The spans a grouping is by, for the rows of those without an event.
pub(super) struct Spans {
    width: Option<i64>,
    /// Where a span starts, other than the epoch.
    origin: Option<Term>,
    unknown: Unknown,
}

impl Spans {
    fn width(&self) -> Limit<Duration> {
        match self.width {
            Some(seconds) => Limit::stated(Duration::seconds(seconds)),
            None => Limit::any(&self.unknown, None),
        }
    }

    /// The start of the span a time is in.
    fn start(&self, time: Term) -> Term {
        let bin = Term::call("bin", vec![time]).with("width", self.width());
        match &self.origin {
            Some(origin) => bin.with("origin", origin.again()),
            None => bin,
        }
    }
}

/// How far a zone written `+02:00` is from UTC, in seconds.
fn offset(zone: &str) -> Option<i64> {
    if matches!(zone, "UTC" | "Z" | "GMT") {
        return Some(0);
    }
    let (sign, rest) = match zone.split_at_checked(1)? {
        ("+", rest) => (1, rest),
        ("-", rest) => (-1, rest),
        _ => return None,
    };
    let (hours, minutes) = rest.split_once(':')?;
    let two = |of: &str| {
        (of.len() == 2 && of.bytes().all(|b| b.is_ascii_digit()))
            .then(|| of.parse::<i64>().ok())
            .flatten()
    };
    Some(sign * (two(hours)? * 3600 + two(minutes)? * 60))
}

impl Lowerer<'_> {
    /// `bucket()`, or `timeChart()`, whose `series` is the field.
    pub(super) fn bucket(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        if !self.buckets(call, flow, at) {
            self.box_call(call, flow, at);
        }
    }

    /// The spans a call asks for. `None` where a zone has a name, whose clock
    /// may change between two of them.
    fn spans(&mut self, call: &Call, at: ByteSpan) -> Option<Spans> {
        let written = match call.get("span") {
            None => None,
            Some(span) => Some(span.literal(self.query)?),
        };
        let width = match written.as_deref() {
            // How the time searched is cut then is not said, nor are the
            // rounded spans that `buckets` gives.
            None | Some("auto") => None,
            Some(span) => {
                // One of them alone says the span.
                if call.get("buckets").is_some() || call.get("minSpan").is_some() {
                    return None;
                }
                Some(text::seconds(span)?)
            }
        };
        let zone = match call.get("timezone") {
            None => None,
            Some(zone) => Some(offset(&zone.literal(self.query)?)),
        };
        let any = |of: &Self| {
            let any = Term::any(&of.profile.unknown("bucket_origin"));
            Some(of.at(any, at))
        };
        let origin = match (width, zone) {
            // Any clock starts these where UTC does.
            (Some(width), _) if QUARTER % width == 0 => None,
            (_, Some(None)) => return None,
            (Some(width), Some(Some(offset))) if DAY % width == 0 => {
                let origin = -offset.rem_euclid(width);
                (origin != 0).then(|| {
                    let origin = Constant::Time(origin.saturating_mul(1_000_000_000));
                    self.at(Term::constant(origin), at)
                })
            }
            _ => any(self),
        };
        Some(Spans {
            width,
            origin,
            unknown: self.profile.unknown("bucket_span"),
        })
    }

    fn buckets(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        // The time is the event's, or the `@timestamp` an earlier stage made.
        let made = flow.cols.made.contains("@timestamp");
        if !call.only(&[
            "span", "buckets", "minSpan", "field", "series", "function", "limit", "timezone",
        ]) || (!made && (flow.cols.no_time || flow.cols.changed))
        {
            return false;
        }
        let series = match call.get("limit") {
            None => Limit::by(From::Default, SERIES),
            Some(limit) => match limit.literal(self.query).and_then(|n| n.parse().ok()) {
                Some(n) => Limit::stated(n),
                None => return false,
            },
        };
        let fields = call.all("field").into_iter().chain(call.all("series"));
        let Some(fields) = fields
            .map(|a| a.literal(self.query))
            .collect::<Option<Vec<String>>>()
        else {
            return false;
        };
        let Some(spans) = self.spans(call, at) else {
            return false;
        };
        let mut folds = Folds::default();
        match call.get("function") {
            Some(function) => {
                let function = function.clone();
                if self
                    .folded_alone(&function, &flow.cols, &mut folds)
                    .is_none()
                {
                    return false;
                }
            }
            None => {
                let count = self.at(Aggregate::new("_count", Agg::Rows), at);
                folds.counted("_count", count);
            }
        }
        let time = if made {
            let millis = self.read("@timestamp", &flow.cols, at).0;
            let number = self.at(Term::call("cast", vec![millis]).with("to", "real"), at);
            let time = Term::call("cast", vec![number])
                .with("to", "time")
                .with("unit", "1ms");
            self.at(time, at)
        } else {
            self.at(Term::field("$time", None), at)
        };
        let start = self.at(spans.start(time), at);
        self.node(flow, at, |plan| {
            plan.map(vec![("_bucket".to_owned(), start)])
        });
        flow.cols.set("_bucket", false);
        if !fields.is_empty() {
            self.s.bound(
                "bucket series",
                series,
                "bucket() and timeChart() keep so many values of their field, those with the greatest numbers, and drop the others",
            );
        }
        let keys: Vec<String> = std::iter::once("_bucket".to_owned())
            .chain(fields)
            .collect();
        let groups = Limit::by(From::Default, GROUPS.0);
        folds.spans = Some(spans);
        self.grouped(flow, at, keys, Some(groups), folds);
        true
    }

    /// The rows of the spans without an event, if there are any, and the start
    /// of each span in milliseconds.
    pub(super) fn spanned(
        &mut self,
        flow: &mut Flow,
        at: ByteSpan,
        spans: &Spans,
        keys: &[String],
        zeros: &[String],
    ) {
        let yes = |of: &Self| of.at(Term::constant(Constant::Bool(true)), at);
        let mut set: Vec<(String, Term)> = vec![("$empty".to_owned(), yes(self))];
        for name in zeros {
            let zero = self.at(Term::constant(Constant::Int(0)), at);
            set.push((name.clone(), zero));
        }
        // A search with no rule around it has no start and no end: then no row
        // is added.
        let first = self.at(Term::edge(true), at);
        let first = self.at(spans.start(first), at);
        let now = self.at(Term::now(), at);
        let end = self.at(Term::edge(false), at);
        let end = self.at(Term::call("coalesce", vec![end, now.again()]), at);
        let first = Term::call("coalesce", vec![first, now]);
        let fill = Fill {
            keys: keys.iter().filter(|k| *k != "_bucket").cloned().collect(),
            axis: "_bucket".to_owned(),
            from: self.at(first, at),
            to: end,
            step: spans.width().json(),
            set,
            on_empty: OnEmpty::Row,
        };
        self.node(flow, at, |plan| plan.fill(fill));
        let every = self.at(Predicate::literal(Truth::True), at);
        let empty = self.at(Term::field("$empty", None), at);
        let empty = self.at(Predicate::present(empty), at);
        let empty = self.at(Predicate::settle(empty), at);
        let met = self.at(Predicate::not(empty), at);
        let either = Predicate::open(&self.profile.unknown("empty_bucket"), met, every);
        let either = self.at(either, at);
        self.node(flow, at, |plan: Plan| plan.filter(either));
        let start = self.at(Term::field("_bucket", None), at);
        let millis = Term::call("cast", vec![start])
            .with("to", "int")
            .with("unit", "1ms");
        let millis = self.at(millis, at);
        self.node(flow, at, |plan| {
            plan.map(vec![("_bucket".to_owned(), millis)])
                .with("drop", crate::form::list(vec![crate::form::text("$empty")]))
        });
    }
}

#[cfg(test)]
mod tests {
    use super::offset;

    #[test]
    fn a_zone_is_a_distance_from_utc() {
        assert_eq!(offset("UTC"), Some(0));
        assert_eq!(offset("+02:00"), Some(7200));
        assert_eq!(offset("-05:30"), Some(-19_800));
        assert_eq!(offset("Europe/Copenhagen"), None);
        assert_eq!(offset("+2"), None);
    }
}
