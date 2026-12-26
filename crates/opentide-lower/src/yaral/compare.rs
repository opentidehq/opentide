//! Comparisons, patterns, lists and Search's grouped fields.
//!
//! Proved: [`Compare::read`] keeps a comparison's sense, and
//! [`Compare::swapped`] is it with its sides the other way round.
//!
//! Verus: pending #5246
use std::slice;

use opentide_core::ByteSpan;
use opentide_yaral::reading::{Call, Kind, Part, Sign, Within};
use vstd::prelude::*;

use super::expr::{is_literal, regex_literal};
use super::fields::{self, Raw};
use super::funcs::string_of;
use super::kinds::Typed;
use super::{Ctx, Lowering};
use crate::form::{Choice, Constant, Op, Predicate, Term, Unknown, Value, list, object, text};
use crate::words::{As, Case, Dialect, Span, Truth};

/// What a comparison's operator is, with its sense.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Compare {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

verus! {

impl Compare {
    /// The sign that is written for it.
    pub(super) open spec fn sign(self) -> Sign {
        match self {
            Compare::Eq => Sign::Eq,
            Compare::Ne => Sign::Ne,
            Compare::Lt => Sign::Lt,
            Compare::Le => Sign::Le,
            Compare::Gt => Sign::Gt,
            Compare::Ge => Sign::Ge,
        }
    }

    /// Whether two numbers pass it.
    pub(super) open spec fn orders(self, a: int, b: int) -> bool {
        match self {
            Compare::Eq => a == b,
            Compare::Ne => a != b,
            Compare::Lt => a < b,
            Compare::Le => a <= b,
            Compare::Gt => a > b,
            Compare::Ge => a >= b,
        }
    }
}

} // verus!
#[verus_verify]
impl Compare {
    /// The comparison a written sign makes.
    #[verus_spec(r =>
        ensures
            r.sign() == sign,
    )]
    pub(super) const fn read(sign: Sign) -> Self {
        match sign {
            Sign::Eq => Self::Eq,
            Sign::Ne => Self::Ne,
            Sign::Lt => Self::Lt,
            Sign::Le => Self::Le,
            Sign::Gt => Self::Gt,
            Sign::Ge => Self::Ge,
        }
    }

    /// The same comparison with its sides the other way round.
    #[verus_spec(r =>
        ensures
            forall|a: int, b: int| #[trigger] r.orders(a, b) == self.orders(b, a),
    )]
    pub(super) const fn swapped(self) -> Self {
        match self {
            Self::Lt => Self::Gt,
            Self::Le => Self::Ge,
            Self::Gt => Self::Lt,
            Self::Ge => Self::Le,
            other => other,
        }
    }
}

impl Lowering<'_, '_> {
    // unproved(pending #5246)
    pub(super) fn comparison(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        if Self::has_quantifier(expr) && self.quantified.is_none() {
            if let Some(made) = self.quantify(expr, ctx, depth) {
                return made;
            }
            return self.boxed_truth(expr, ctx);
        }
        self.comparison_of(expr, ctx, depth)
    }

    // unproved(pending #5246)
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
    pub(super) fn call_truth(&mut self, expr: &Part, of: &Call, ctx: Ctx, depth: u32) -> Predicate {
        if Self::has_quantifier(expr) && self.quantified.is_none() {
            if let Some(made) = self.quantify(expr, ctx, depth) {
                return made;
            }
            return self.boxed_truth(expr, ctx);
        }
        self.call_truth_of(expr, of, ctx, depth)
    }

    // unproved(pending #5246)
    pub(super) fn comparison_of(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        let at = expr.at;
        let Kind::Compare(left, sign, right, nocase) = &expr.is else {
            return self.boxed_truth(expr, ctx);
        };
        let (mut left, mut right): (&Part, &Part) = (left, right);
        let mut op = Compare::read(*sign);
        let nocase = *nocase;
        if let Some(pattern) = regex_literal(right).or_else(|| regex_literal(left)) {
            let other = if regex_literal(right).is_some() {
                left
            } else {
                right
            };
            if !matches!(op, Compare::Eq | Compare::Ne) {
                return self.boxed_truth(expr, ctx);
            }
            let other = self.value(other, ctx, depth + 1);
            // `!=` is `not =`: it holds where the value is missing.
            return if op == Compare::Ne {
                self.pattern(other, slice::from_ref(pattern), nocase, at, Truth::True)
                    .negated()
            } else {
                self.pattern(other, slice::from_ref(pattern), nocase, at, Truth::False)
            };
        }
        if let Some(found) = self.grouped(left, right, op, nocase, ctx, at) {
            return found;
        }
        if is_literal(left) && !is_literal(right) {
            std::mem::swap(&mut left, &mut right);
            op = op.swapped();
        }
        let textual = string_of(right).is_some();
        let bounds_a_window = matches!(left.is, Kind::Bound(_));
        let enums = [left, right].map(|side| matches!(self.typed(side), Typed::Enum(_)));
        if enums.contains(&true) && !matches!(op, Compare::Eq | Compare::Ne) {
            // They compare by the numbers of the values, which the catalogue
            // does not have.
            return self.boxed_as(expr, "yaral.enum_order", ctx);
        }
        let case = self.case_between(nocase, left, right);
        let left = self.value(left, ctx, depth + 1);
        let right = self.value(right, ctx, depth + 1);
        let negated = op == Compare::Ne;
        let test = match op {
            Compare::Eq | Compare::Ne => Op::Eq(case),
            Compare::Lt => Op::Lt,
            Compare::Le => Op::Le,
            Compare::Gt => Op::Gt,
            Compare::Ge => Op::Ge,
        };
        // What is still missing here is a zero value without a name, which is
        // no other value.
        let missing = if negated { Truth::True } else { Truth::False };
        let mut made = Predicate::test(left, test, vec![right], missing);
        if enums == [true, true] {
            made = made.both_missing(if negated { Truth::False } else { Truth::True });
        }
        // The page compares the bounds of a window with a timestamp's text.
        if bounds_a_window && textual {
            made = made.converted(As::Time);
        }
        if negated { made.negated() } else { made }
    }

    /// A regular expression test. A leading `(?i)` is its case. `missing` is
    /// what it gives of a missing value, negated or not.
    pub(super) fn pattern(
        &mut self,
        of: Term,
        readings: &[String],
        nocase: bool,
        at: ByteSpan,
        missing: Truth,
    ) -> Predicate {
        // The readings of a text have the same letters.
        let first = readings.first().map_or("", String::as_str);
        let (_, case) = self.case_of_pattern(first, nocase);
        let texts: Vec<String> = readings
            .iter()
            .map(|text| self.case_of_pattern(text, nocase).0.to_owned())
            .collect();
        let pattern = self.text_of(&texts, at);
        Predicate::test(
            of,
            Op::Regex(case, Dialect::Re2, "", Span::Part),
            vec![pattern],
            missing,
        )
    }

    /// A text, which is one of two where the literal has an unknown escape.
    pub(super) fn text_of(&self, readings: &[String], at: ByteSpan) -> Term {
        let place = self.session.place(at);
        let term = |text: &str| Term::text(text).at(place, self.session.via());
        match readings {
            [short, long] => {
                let why = self.profile.unknown("string_escape");
                Term::open(&why, term(short), term(long)).at(place, self.session.via())
            }
            _ => term(readings.first().map_or("", String::as_str)),
        }
    }

    /// A grouped field of Search (`ip = "1.2.3.4"`): any of its fields. Only
    /// `=` and `!=` with a text that is not empty, the group on the left.
    // unproved(pending #5246)
    pub(super) fn grouped(
        &mut self,
        left: &Part,
        right: &Part,
        op: Compare,
        nocase: bool,
        ctx: Ctx,
        at: ByteSpan,
    ) -> Option<Predicate> {
        if !self.search {
            return None;
        }
        let Kind::Word(name) = &left.is else {
            return None;
        };
        let fields = grouped_fields(name)?;
        // What an empty text finds in a group is on no page, so it is compared
        // as any word that stands alone is: with a box.
        let value = string_of(right).filter(|text| !text.is_empty())?;
        let negated = match op {
            Compare::Eq => false,
            Compare::Ne => true,
            _ => return None,
        };
        let input = self.input_named("")?;
        let place = self.session.place(at);
        let mut tests = Vec::new();
        for field in fields {
            let raw: Vec<Raw> = field.split('.').map(|n| Raw::Name(n.to_owned())).collect();
            let path = fields::walk(fields::Root::Event, &raw);
            let column = if path
                .steps
                .iter()
                .any(|s| matches!(s, fields::Step::Field { repeated: true, .. }))
            {
                let made = self.inputs[input].quantified(self.profile, &path, place);
                let mut body = Predicate::test(
                    made.leaf,
                    Op::Eq(self.case_of(nocase, Some(&value))),
                    vec![Term::text(&value).at(place, &[])],
                    Truth::False,
                )
                .at(place, &[]);
                for (list_term, element) in made.levels.into_iter().rev() {
                    body = Predicate::some(list_term, &element, body).at(place, &[]);
                }
                tests.push(body);
                continue;
            } else {
                self.column(input, &path, false, at, ctx)
            };
            tests.push(
                Predicate::test(
                    column,
                    Op::Eq(self.case_of(nocase, Some(&value))),
                    vec![Term::text(&value).at(place, &[])],
                    Truth::False,
                )
                .at(place, &[]),
            );
        }
        let any = Predicate::some_of(tests);
        Some(if negated {
            Predicate::not(Predicate::settle(any.at(place, &[])).at(place, &[]))
        } else {
            any
        })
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
                    several(&self.profile.unknown("column_type"), tests.into())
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

/// The column of a reference a path reads.
pub(super) fn one_of_reference(path: &fields::Path) -> String {
    fields::written(
        path.steps
            .iter()
            .take_while(|s| matches!(s, fields::Step::Field { .. }))
            .cloned()
            .collect::<Vec<_>>()
            .as_slice(),
    )
}

/// The fields a grouped field of Search stands for, as the search syntax
/// reference lists them.
pub(super) fn grouped_fields(name: &str) -> Option<&'static [&'static str]> {
    Some(match name.to_ascii_lowercase().as_str() {
        "domain" => &[
            "about.administrative_domain",
            "about.asset.network_domain",
            "network.dns.questions.name",
            "network.dns_domain",
            "principal.administrative_domain",
            "principal.asset.network_domain",
            "target.administrative_domain",
            "target.asset.hostname",
            "target.asset.network_domain",
            "target.hostname",
        ],
        "email" => &[
            "intermediary.user.email_addresses",
            "network.email.from",
            "network.email.to",
            "principal.user.email_addresses",
            "security_result.about.user.email_addresses",
            "target.user.email_addresses",
        ],
        "file_path" => &[
            "principal.file.full_path",
            "principal.process.file.full_path",
            "principal.process.parent_process.file.full_path",
            "target.file.full_path",
            "target.process.file.full_path",
            "target.process.parent_process.file.full_path",
        ],
        "hash" => &[
            "about.file.md5",
            "about.file.sha1",
            "about.file.sha256",
            "principal.process.file.md5",
            "principal.process.file.sha1",
            "principal.process.file.sha256",
            "security_result.about.file.sha256",
            "target.file.md5",
            "target.file.sha1",
            "target.file.sha256",
            "target.process.file.md5",
            "target.process.file.sha1",
            "target.process.file.sha256",
        ],
        "hostname" => &[
            "intermediary.hostname",
            "observer.hostname",
            "principal.asset.hostname",
            "principal.hostname",
            "src.asset.hostname",
            "src.hostname",
            "target.asset.hostname",
            "target.hostname",
        ],
        "ip" => &[
            "intermediary.ip",
            "observer.ip",
            "principal.artifact.ip",
            "principal.asset.ip",
            "principal.ip",
            "src.artifact.ip",
            "src.asset.ip",
            "src.ip",
            "target.artifact.ip",
            "target.asset.ip",
            "target.ip",
        ],
        "namespace" => &["principal.namespace", "src.namespace", "target.namespace"],
        "process_id" => &[
            "principal.process.parent_process.pid",
            "principal.process.parent_process.product_specific_process_id",
            "principal.process.pid",
            "principal.process.product_specific_process_id",
            "target.process.parent_process.pid",
            "target.process.parent_process.product_specific_process_id",
            "target.process.pid",
            "target.process.product_specific_process_id",
        ],
        "user" => &[
            "about.user.userid",
            "observer.user.userid",
            "principal.user.user_display_name",
            "principal.user.userid",
            "principal.user.windows_sid",
            "src.user.userid",
            "target.user.user_display_name",
            "target.user.userid",
            "target.user.windows_sid",
        ],
        _ => return None,
    })
}
