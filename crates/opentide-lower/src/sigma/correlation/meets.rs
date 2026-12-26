//! The rows at which the condition of a correlation holds.
use opentide_core::ByteSpan;
use opentide_sigma::rule::{Scalar, Threshold};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::correlated::{is_compared, wants_all};
use super::super::field::constant;
use super::super::unknown;
#[cfg(verus_keep_ghost)]
use super::names_of;
#[cfg(verus_keep_ghost)]
use super::says::{gives_what_passes, readings};
use super::{Not, Read, Rows, Whole};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Plan, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
use crate::session::Session;
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

impl Whole<'_> {
    /// The rows at which the condition holds.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            rows.counts@.len() == readings(*self.of),
        ensures
            r is Ok <==> (self.of.condition matches Some(c) && is_compared(c)),
            r matches Ok(made) ==> forall|p: means::Plan| #[trigger] says_plan(made.formal(), p)
                ==> exists|q: means::Plan| #[trigger] says_plan(rows.plan.formal(), q)
                    && gives_what_passes(*self.of, q, p, names_of(rows.counts@)),
    )]
    pub(super) fn meets(&self, session: &Session<'_>, rows: Rows) -> Read<Plan> {
        let Some(condition) = &self.of.condition else {
            return Err(Not("correlation.condition", Why::Unresolved));
        };
        if condition.compare.is_empty() {
            return Err(Not("correlation.condition", Why::Unresolved));
        }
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
                    Predicate::one_of(&unknown("value_fields"), readings)
                }
            })
        };
        let meets = Predicate::open(&unknown("time_frame"), reading("")?, reading("::fixed")?);
        let at: ByteSpan = session.place(condition.at);
        Ok(rows.plan.filter(meets.at(at, session.via())))
    }
}

/// Whether a condition holds when every rule matched, and at no smaller number.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == wants_all(*condition, rules as int),
)]
pub(super) fn only_all(condition: &Threshold, rules: usize) -> bool {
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
