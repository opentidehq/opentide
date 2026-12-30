//! `parse` and `parse-kv`.
//!
//! Verus: pending #5243

use super::columns::list_of;
use crate::form::{Predicate, Term};
use crate::kql::Kql;
use crate::kql::scalar::Row;
use crate::kql::tree::{Parse, Piece};
use crate::kql::types::{Table, Type};
use crate::words::BoxRows;
use opentide_core::ByteSpan;

impl Kql<'_> {
    /// `parse`: one pattern over the whole text, whose groups are the columns.
    /// Where it does not match, or a value is not of its type, every column is
    /// empty.
    pub(super) fn parsed(&mut self, table: Table, of: &Parse, at: ByteSpan) -> Table {
        let name = if of.only { "parse-where" } else { "parse" };
        let written = crate::kql::parse::pattern(&of.parts, of.regex, &of.flags)
            // Of two captures of one name Kusto makes two columns, which no row
            // of a module has.
            .filter(|written| {
                let names = &written.columns;
                (names.iter().enumerate()).all(|(i, (n, _))| names[..i].iter().all(|(m, _)| m != n))
            });
        let (Some(column), Some(written)) = (&of.of, written) else {
            let mut table = self.unlowered(name, at, table, BoxRows::Each);
            for part in &of.parts {
                if let Piece::Column(name, _, ty) = part {
                    table.set(name, *ty);
                }
            }
            return self.never_missing(table);
        };
        let text = self.typed(column, Type::Str, &mut Row::of(&table));
        let relaxed = of.relaxed;
        let mut values = Vec::new();
        let mut whole = vec![crate::kql::parse::matches(&written, text.again())];
        for (n, (name, ty)) in written.columns.iter().enumerate() {
            let group = i64::try_from(n + 1).unwrap_or(i64::MAX);
            let of = crate::kql::parse::group(&written, group, text.again());
            let value = if *ty == Type::Str {
                of
            } else {
                let of = Term::call("trim", vec![of]);
                self.converted(of, Type::Str, *ty)
            };
            if *ty != Type::Str && !relaxed {
                whole.push(Predicate::present(value.again()));
            }
            values.push((name.clone(), value, *ty));
        }
        let mut table = table;
        // One test for all of them, worked out once.
        let fits = if whole.len() == 1 {
            whole.remove(0)
        } else {
            Predicate::all(whole)
        };
        let hidden = "parse::fits";
        let mut set = Vec::new();
        for (name, value, ty) in values {
            let other = (ty == Type::Str).then(|| Term::text(""));
            let when = Predicate::truth(Term::field(hidden, None));
            set.push((name.clone(), Term::choose(vec![(when, value)], other)));
            table.set(&name, ty);
        }
        let only = of.only;
        table.with(|plan| {
            let plan = plan.map(vec![(hidden.to_owned(), Term::bool(fits))]);
            let plan = if only {
                plan.filter(Predicate::truth(Term::field(hidden, None)))
            } else {
                plan
            };
            plan.map(set).with("drop", list_of(&[hidden.to_owned()]))
        })
    }
}
