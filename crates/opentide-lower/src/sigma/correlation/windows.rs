//! The numbers beside each row: aggregates over the time frame that ends at it, and over the one of
//! a grid that it lies in.
#[cfg(verus_keep_ghost)]
use opentide_sigma::rule::Correlation;
use opentide_sigma::rule::{Scalar, Word};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::correlated::{Rules, fields_of, percent};
use super::super::unknown;
#[cfg(verus_keep_ghost)]
use super::says::{gives_numbers, readings};
use super::{FIRST, LAST, Not, RULE, Read, Rows, Whole, by, counted, missing_key};
#[cfg(verus_keep_ghost)]
use super::{is_whole, names_of};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{
    Agg, Aggregate, Choice, Frame, Keys, Order, Plan, Predicate, Term, Value as _, Why, int, list,
    object, text,
};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
use crate::words::{Edges, Method};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

/// The time of the first event in the time frame of a grid.
const FIRST_FIXED: &str = "sigma::first::fixed";

verus! {

/// Whether a type counts something, and the correlation has what that needs besides its condition.
pub(super) open spec fn can_count(of: Correlation, nested: bool) -> bool {
    let kind = of.kind->0.text@;
    let fields = fields_of(of).len();
    if kind == "temporal"@ {
        fields == 0
    } else if kind == "event_count"@ {
        fields == 0 && !nested
    } else if kind == "value_count"@ {
        fields > 0
    } else {
        &&& fields == 1
        &&& kind == "value_sum"@ || kind == "value_avg"@ || kind == "value_median"@ || (kind
            == "value_percentile"@ && percent(of) is Some)
    }
}

} // verus!

impl Whole<'_> {
    /// The rows of all rules with the numbers that the condition compares.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r matches Ok(rows) ==> rows.counts@.len() == readings(*self.of),
            r matches Ok(rows) ==> forall|rules: Rules, p: means::Plan|
                #[trigger] is_whole(*self, rules) && #[trigger] says_plan(rows.plan.formal(), p)
                    ==> exists|q: means::Plan| #[trigger] says_plan(input.formal(), q)
                        && gives_numbers(rules, *self.of, self.inner, q, p, names_of(rows.counts@)),
            forall|rules: Rules| #[trigger] is_whole(*self, rules)
                ==> (r is Ok <==> can_count(*self.of, self.nested)),
    )]
    pub(super) fn numbers(&self, input: Plan) -> Read<Rows> {
        let fields: &[Word] = self.of.condition.as_ref().map_or(&[], |c| &c.fields);
        let counts = match self.kind {
            "temporal" => {
                if !fields.is_empty() {
                    return Err(Not("correlation.condition.field", Why::Unsupported));
                }
                vec![vec![Agg::Distinct(Term::field(RULE, None))]]
            }
            "temporal_ordered" => return Err(Not("temporal_ordered", Why::Unsupported)),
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
                self.number(fields)?
            }
            _ => return Err(Not("correlation.type", Why::Unsupported)),
        };
        Ok(self.windows(input, counts))
    }

    /// One aggregate of a field's numbers.
    fn number(&self, fields: &[Word]) -> Read<Vec<Vec<Agg>>> {
        let [field] = fields else {
            return Err(Not("correlation.condition.field", Why::Unresolved));
        };
        let of = Term::field(&counted(&field.text), None);
        let percentile = |of, p| {
            let why = unknown("percentile");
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
    fn windows(&self, input: Plan, counts: Vec<Vec<Agg>>) -> Rows {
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
        let mut fixed = fixed;
        if self.inner {
            aggs.push(Aggregate::new(FIRST, Agg::Min(self.time())));
            fixed.push(Aggregate::new(FIRST_FIXED, Agg::Min(self.time())));
        }
        let edges = object(vec![
            (
                "span",
                list(vec![text(&format!("-{}", self.within.text())), text("0s")]),
            ),
            ("of", self.time().json()),
            (
                "edges",
                Choice::open(&unknown("edge"), Edges::Closed, Edges::LeftOpen).json(),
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
                Keys::by(keys(), missing_key()),
                Order::default(),
                Frame::All,
                aggs,
            )
            .with("frame", edges)
            .window(
                Keys::by(binned, missing_key()),
                Order::default(),
                Frame::All,
                fixed,
            );
        let plan = if self.inner {
            // The first of those that were counted, in the time frame that the product has.
            let first = |of| Term::field(of, None);
            let first = Term::open(&unknown("time_frame"), first(FIRST), first(FIRST_FIXED));
            plan.map(vec![
                (FIRST.to_owned(), first),
                (LAST.to_owned(), self.time()),
            ])
        } else {
            plan
        };
        Rows {
            plan,
            counts: names,
        }
    }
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
