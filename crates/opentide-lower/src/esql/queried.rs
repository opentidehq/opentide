//! `x IN (FROM …)`: whether a value is in the one column of another query.
//!
//! The query is a plan of its own, evaluated once, with one row: how many rows it gives, how
//! many of them have no value or several, and the values of the others. A field of several
//! values equals nothing, as in `==`, so it is a null of the list (measured on 9.5.6).
//!
//! Verus: pending #5242

use opentide_core::ByteSpan;
use opentide_esql::reading::{Expr, Pipeline};
use vstd::prelude::*;

use super::condition::negated_if;
use super::expr::{Lower, Stands, pure_of};
use crate::form::{Agg, Aggregate, Argument, Constant, Keys, Op, Plan, Predicate, Term};
use crate::words::{Elements, OnEmpty, Truth};

/// The name of the plan of a query in parentheses: where it stands in the text says which.
fn found_name(at: ByteSpan) -> String {
    format!("in::{}", at.start)
}

/// A value, and null for one of several. `one` says that it is never several.
fn single(of: Term, one: bool) -> Term {
    if one {
        return of;
    }
    let size = Term::call("size", vec![of.again()]);
    let alone = vec![Term::constant(Constant::Int(1))];
    let alone = Predicate::test(size, Op::Eq(None), alone, Truth::False);
    Term::choose(vec![(alone, of)], None)
}

/// Whether one of the counts of the row that a query is, is more than none.
fn some(found: &Plan, count: &str) -> Predicate {
    let zero = vec![Term::constant(Constant::Int(0))];
    Predicate::test(
        Term::scalar(found.again(), count),
        Op::Gt,
        zero,
        Truth::False,
    )
}

impl Lower<'_> {
    /// `x IN (FROM …)`.
    pub(super) fn in_queried(
        &mut self,
        left: &Expr,
        negated: bool,
        sub: &Pipeline,
        stands: Stands,
    ) -> Predicate {
        let left = self.value(left, stands);
        let name = found_name(sub.at);
        if !self.s.has_plan(&name) {
            let rows = self.found(sub);
            let _ = self.s.plan(&name, rows, true);
        }
        let found = Plan::named(&name);
        let values = vec![Term::scalar(found.again(), "values")];
        let is = Predicate::test(
            single(left.term, left.one),
            Op::Eq(None),
            values,
            Truth::Unknown,
        )
        .elements(Elements::Any);
        let unknown = Predicate::all(vec![
            some(&found, "nulls"),
            Predicate::literal(Truth::Unknown),
        ]);
        let of = Predicate::all(vec![
            some(&found, "rows"),
            Predicate::some_of(vec![is, unknown]),
        ]);
        negated_if(negated, of)
    }

    /// The one row that stands for a query whose column values are looked for.
    fn found(&mut self, sub: &Pipeline) -> Plan {
        let env = std::mem::take(&mut self.env);
        let (plan, _) = self.subquery(sub);
        let inner = std::mem::replace(&mut self.env, env);
        let (read, one) = match (inner.columns.list(), inner.open) {
            ([(_, column)], false) => (Term::field(&column.stored, None), column.one),
            // Elasticsearch refuses a query of several columns. Which one it is where the
            // query does not say is asked of the engine.
            _ => {
                let of = pure_of("IN", vec![Argument::Row]);
                (
                    Term::boxed(of).at(self.s.place(sub.at), self.s.via()),
                    false,
                )
            }
        };
        let missing = Predicate::not(Predicate::present(single(read.again(), one)));
        plan.group(
            Keys::None,
            vec![
                Aggregate::new("rows", Agg::Rows),
                Aggregate::new("nulls", Agg::Rows).only(missing),
                Aggregate::new("values", Agg::Set(single(read, one))),
            ],
            OnEmpty::Row,
        )
    }
}
