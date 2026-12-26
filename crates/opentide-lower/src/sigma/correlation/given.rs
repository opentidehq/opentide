//! The columns that a correlation reads of the rows of each rule: its keys, the counted values,
//! which rule a row is of and, over another correlation, when it was.
use opentide_sigma::rule::Word;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::correlated::{are_fields, fields_of};
use super::super::{Rules, unknown};
#[cfg(verus_keep_ghost)]
use super::is_whole;
#[cfg(verus_keep_ghost)]
use super::says::all_give_columns;
use super::{FIRST, LAST, Not, RULE, Read, TIME, Whole, by, counted, once_each};
use crate::form::{Constant, Plan, Term, Why};

impl Whole<'_> {
    /// The field of a rule that a name of the correlation is: an alias, or itself.
    fn field<'n>(&'n self, rules: &Rules<'_>, name: &'n Word, rule: &Word) -> Read<&'n str> {
        let Some(alias) = self.of.aliases.iter().find(|a| a.name.text == name.text) else {
            return Ok(&name.text);
        };
        alias
            .fields
            .iter()
            .find(|(of, _)| rules.same(&of.text, &rule.text))
            .map(|(_, field)| field.text.as_str())
            .ok_or(Not("correlation.aliases", Why::Unresolved))
    }

    /// The field in the rows of a rule. Those of a correlation have its keys, and those of one that
    /// counts the event's own fields too.
    fn column(&self, rules: &Rules<'_>, name: &Word, rule: &Word) -> Read<Term> {
        let field = self.field(rules, name, rule)?;
        let Some(inner) = rules.correlation(rule) else {
            return Ok(Term::field(field, None));
        };
        if inner.group_by.iter().any(|key| key.text == field) {
            return Ok(Term::field(&by(field), None));
        }
        match inner.kind.as_ref().map(|k| k.text.as_str()) {
            Some(kind) if !kind.starts_with("temporal") => Ok(Term::field(field, None)),
            _ => Err(Not("correlation.group-by", Why::Unsupported)),
        }
    }

    /// The rows of each rule with the columns that this correlation reads.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            is_whole(*self, rules.said()),
            inputs@.len() == self.of.rules@.len(),
        ensures
            r matches Ok(made) ==> all_give_columns(rules.said(), *self.of, inputs@, made@),
            r is Ok <==> are_fields(rules.said(), *self.of, self.of.group_by@) && are_fields(
                rules.said(),
                *self.of,
                fields_of(*self.of),
            ),
    )]
    pub(super) fn inputs(&self, rules: &Rules<'_>, inputs: Vec<Plan>) -> Read<Vec<Plan>> {
        let of = self.of;
        let fields = of.condition.iter().flat_map(|c| once_each(&c.fields));
        let mut made = Vec::with_capacity(inputs.len());
        for (n, (plan, rule)) in inputs.into_iter().zip(&of.rules).enumerate() {
            let mut set = Vec::new();
            for key in self.keys() {
                let column = self.column(rules, key, rule)?;
                set.push((by(&key.text), value(&column)));
            }
            for field in fields.clone() {
                let column = self.column(rules, field, rule)?;
                let term = if self.kind == "value_count" {
                    value(&column)
                } else {
                    number(&column)
                };
                set.push((counted(&field.text), term));
            }
            if self.kind.starts_with("temporal") {
                set.push((
                    RULE.to_owned(),
                    Term::constant(Constant::Int(i64::try_from(n).unwrap_or(i64::MAX))),
                ));
            }
            if self.nested {
                let time = if rules.is_correlation(rule) {
                    let why = unknown("nested_time");
                    Term::open(&why, Term::field(LAST, None), Term::field(FIRST, None))
                } else {
                    Term::field("$time", None)
                };
                set.push((TIME.to_owned(), time));
            }
            made.push(if set.is_empty() { plan } else { plan.map(set) });
        }
        Ok(made)
    }
}

/// A value as a number: a whole one where it is that, so that a large one keeps every digit.
fn number(of: &Term) -> Term {
    let whole = Term::call("cast", vec![of.again()])
        .with("to", "int")
        .with("fraction", "missing");
    let decimal = Term::call("cast", vec![of.again()]).with("to", "real");
    Term::call("coalesce", vec![whole, decimal])
}

/// A value that is compared as a key.
fn value(of: &Term) -> Term {
    let as_text = || Term::call("cast", vec![of.again()]).with("to", "string");
    let lower = Term::call("lower", vec![as_text()]).with("case", "ascii");
    Term::open(&unknown("key_case"), as_text(), lower)
}
