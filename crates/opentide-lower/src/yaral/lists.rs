//! `in`: a value in a reference list or in a column of a data table.
//!
//! Verus: pending #5246

#[cfg(verus_keep_ghost)]
use super::expr::gives_truth;
#[cfg(verus_keep_ghost)]
use vstd::prelude::{final_, nat, old};
use vstd::prelude::{verus, verus_spec, verus_verify};

use opentide_yaral::reading::{Kind, Part, Within};

use super::kinds::Typed;
use super::{Ctx, Lowering};
use crate::form::{Choice, Constant, Op, Predicate, Term, Unknown, Value, list, object, text};
use crate::words::{Case, Dialect, Span, Truth};

impl Lowering<'_, '_> {
    // unproved(pending #5246)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            covered(*expr, depth as nat) ==> gives_truth(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
    )]
    pub(super) fn within_list(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        if Self::has_quantifier(expr) && self.quantified.is_none() {
            if let Some(made) = self.quantify(expr, ctx, depth) {
                return made;
            }
            return self.boxed_truth(expr, ctx);
        }
        self.within_of(expr, ctx, depth)
    }

    // unproved(pending #5246)
    pub(super) fn within_of(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        let at = expr.at;
        let Kind::In(left, within, right, nocase) = &expr.is else {
            return self.boxed_truth(expr, ctx);
        };
        // The type of a column of a data table is a setting of the table.
        let settled = !matches!(right.is, Kind::Column(..));
        let (name, column) = match &right.is {
            Kind::List(name) => (name.clone(), "value".to_owned()),
            Kind::Column(table, column) => (table.clone(), column.clone()),
            _ => return self.boxed_truth(expr, ctx),
        };
        let nocase = *nocase;
        let case = match self.typed(left) {
            Typed::Text => self.case_of(nocase, None),
            Typed::Plain | Typed::Enum(_) => None,
        };
        let tested = self.value(left, ctx, depth + 1);
        let place = self.session.place(at);
        let via = self.session.via().to_vec();
        let item = Term::field(&column, None).at(place, &via);
        let given = Term::param("v").at(place, &via);
        let meets = match within {
            Within::Cidr => Predicate::test(given, Op::Cidr, vec![item], Truth::False),
            Within::Regex => {
                let case = self
                    .case_of(nocase, None)
                    .unwrap_or_else(|| Choice::of(Case::Exact));
                Predicate::test(
                    given,
                    Op::Regex(case, Dialect::Re2, "", Span::Part),
                    vec![item],
                    Truth::False,
                )
            }
            Within::Plain => {
                let equal = Predicate::test(
                    given.again(),
                    Op::Eq(case),
                    vec![item.again()],
                    Truth::False,
                );
                if settled {
                    equal
                } else {
                    let regex = Op::Regex(
                        self.case_of(nocase, None)
                            .unwrap_or_else(|| Choice::of(Case::Exact)),
                        Dialect::Re2,
                        "",
                        Span::Part,
                    );
                    let network =
                        Predicate::test(given.again(), Op::Cidr, vec![item.again()], Truth::False);
                    let pattern = Predicate::test(given, regex, vec![item], Truth::False);
                    let tests = [equal, network, pattern].map(|t| t.at(place, &via));
                    // Each column has a type of its own.
                    let mut why = self.profile.unknown("column_type");
                    why.id = format!("{}:{name}.{column}", why.id);
                    several(&why, tests.into())
                }
            }
        }
        .at(place, &via);
        let count = crate::form::Aggregate::new("n", crate::form::Agg::Rows).at(place, &via);
        let plan = crate::form::Plan::reference(&name, vec![column])
            .at(place, &via)
            .filter(meets)
            .at(place, &via)
            .group(
                crate::form::Keys::None,
                vec![count],
                crate::words::OnEmpty::Row,
            )
            .at(place, &via);
        let found = Term::scalar(plan, "n")
            .with(
                "params",
                list(vec![list(vec![
                    text("v"),
                    crate::form::Value::json(tested),
                ])]),
            )
            .at(place, &via);
        let zero = Term::constant(Constant::Int(0)).at(place, &via);
        Predicate::test(found, Op::Gt, vec![zero], Truth::False)
    }
}

/// One of several tests, where the query does not say which.
fn several(why: &Unknown, tests: Vec<Predicate>) -> Predicate {
    Predicate::from_json(object(vec![
        ("open", list(tests.into_iter().map(Value::json).collect())),
        ("id", text(&why.id)),
        ("reason", text(&why.reason)),
    ]))
}

verus! {

/// Whether [`Lowering::within_list`] is proved of a part. It is not yet: no part is covered.
pub(super) open spec fn covered(part: Part, depth: nat) -> bool {
    false
}

} // verus!
