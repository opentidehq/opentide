//! `parse kind=regex`: the regular expression that Kusto makes of the stage.
//!
//! Kusto writes one expression and takes its first match, and its query plan prints both the
//! expression and the group of each column (`.show queryplan`, `regex_pattern` and
//! `matching_groups`). Asked of the emulator 1.0.9861 on 2027-01-01:
//! - the flags stand in front, as `(?Us)`;
//! - a text is put in as it is written, in no group of its own: `"a|z" x` is `a|z(.*)`;
//! - `*` is `.*?`, and a `string` column is `(.*)`, as long as can be unless the flag `U` is
//!   there; neither takes a line break without the flag `s`;
//! - a column of another type has white space on both sides, and a group of its type;
//! - the match may begin and end anywhere;
//! - a value that is not of its type (an `int` of ten nines), or whose group takes no part in
//!   the match, leaves the row without a match: Kusto looks for no other.
//!
//! Verus: pending #5243

use vstd::prelude::*;

use super::parse::{are_apart, marked, taken, tested, with_columns};
use crate::form::{Predicate, Term};
use crate::kql::Kql;
use crate::kql::parse::{Written, group};
use crate::kql::scalar::Row;
use crate::kql::texts::groups;
use crate::kql::tree::{Parse, Piece};
use crate::kql::types::{Table, Type};
use crate::words::Case;
use opentide_core::ByteSpan;

/// The expression of some parts, and the number of each column's group; `None` for one that
/// Kusto refuses or that is not read.
// unproved(pending #5243): the meaning of `kind=regex` is a box so far
fn pattern(parts: &[Piece], flags: &str) -> Option<(Written, Vec<i64>)> {
    // Kusto takes the flags of Rust's `regex`, and no `-`.
    if flags.chars().any(|flag| !"imsUuxR".contains(flag)) {
        return None;
    }
    let case = if flags.contains('i') {
        Case::Simple
    } else {
        Case::Exact
    };
    let others = flags.replace('i', "");
    let mut text = if others.is_empty() {
        String::new()
    } else {
        format!("(?{others})")
    };
    let mut columns = Vec::new();
    let mut numbers = Vec::new();
    let mut number: i64 = 0;
    for part in parts {
        match part {
            Piece::Skip => text.push_str(".*?"),
            Piece::Text(of) => {
                // Kusto counts the groups of each text alone. One that is no expression
                // alone (`"(" x ")"`) has none there, and moves the others: a box.
                number = number.checked_add(i64::try_from(groups(of)?).ok()?)?;
                text.push_str(of);
            }
            Piece::Column(name, ty, _) => {
                number = number.checked_add(1)?;
                text.push_str(group_of(*ty)?);
                columns.push((name.clone(), *ty));
                numbers.push(number);
            }
            Piece::Unread => return None,
        }
    }
    let written = Written {
        text,
        case,
        columns,
    };
    Some((written, numbers))
}

/// A column of a type, as Kusto writes it, but for groups within its own, which hold nothing
/// here.
// unproved(pending #5243): as `pattern`
const fn group_of(ty: Type) -> Option<&'static str> {
    match ty {
        Type::Str => Some("(.*)"),
        Type::Int | Type::Long => Some(r"\s*([-+]?\d+)\s*"),
        Type::Real => Some(r"\s*([-+]?\d+(?:\.\d+)?)\s*"),
        Type::Bool => Some(r"\s*((?i)true|false)\s*"),
        Type::Time => Some(r"\s*(.*)\s*"),
        Type::Guid => Some(concat!(
            r"\s*([[:xdigit:]]{8}-[[:xdigit:]]{4}-[[:xdigit:]]{4}-[[:xdigit:]]{4}-[[:xdigit:]]{12}",
            r"|[[:xdigit:]]{32}",
            r"|[\[\{](?:[[:xdigit:]]{8}-[[:xdigit:]]{4}-[[:xdigit:]]{4}-[[:xdigit:]]{4}-[[:xdigit:]]{12}",
            r"|[[:xdigit:]]{32})[\]\}])\s*",
        )),
        Type::Span | Type::Dyn | Type::Unknown => None,
    }
}

#[verus_verify]
impl Kql<'_> {
    /// `parse kind=regex`, and a `parse` with flags that is not, which Kusto refuses.
    // unproved(pending #5243): as `pattern`
    #[verus_verify(external_body)]
    pub(super) fn parsed_by_regex(&mut self, table: Table, of: &Parse, at: ByteSpan) -> Table {
        let made = of.regex.then(|| pattern(&of.parts, &of.flags)).flatten();
        let (Some(column), Some((written, numbers))) = (&of.of, made) else {
            return self.unparsed(table, of, at);
        };
        if !are_apart(&written.columns) {
            return self.unparsed(table, of, at);
        }
        let mut row = Row::of(&table);
        let (term, ty) = self.term(column, &mut row);
        let text = self.converted(term, ty, Type::Str);
        let (fits, set) = self.regex_columns(&written, &numbers, &text);
        with_columns(table, of.only, fits, set, &written.columns)
    }

    /// The test of a text, and the columns that it gives.
    // unproved(pending #5243): as `pattern`
    #[verus_verify(external_body)]
    fn regex_columns(
        &self,
        written: &Written,
        numbers: &[i64],
        text: &Term,
    ) -> (Predicate, Vec<(String, Term)>) {
        let mut whole = vec![tested(written, text)];
        let mut set = Vec::new();
        for (n, (name, ty)) in numbers.iter().zip(&written.columns) {
            if *ty == Type::Str {
                set.push((name.clone(), taken(written, *n, text)));
                continue;
            }
            let got = group(written, *n, text.again());
            let value = self.read_as(Term::call("trim", vec![got]), *ty);
            whole.push(Predicate::present(value.again()));
            set.push((name.clone(), Term::choose(vec![(marked(), value)], None)));
        }
        let fits = if whole.len() == 1 {
            whole.remove(0)
        } else {
            Predicate::all(whole)
        };
        (fits, set)
    }
}

#[cfg(test)]
mod tests {
    use super::{Written, pattern};
    use crate::kql::tree::Piece;
    use crate::kql::types::Type;
    use crate::kql::{Dialect, lower};
    use crate::words::Case;

    fn column(ty: Type) -> Piece {
        Piece::Column("x".to_owned(), ty, ty)
    }

    fn text(of: &str) -> Piece {
        Piece::Text(of.to_owned())
    }

    fn made(parts: &[Piece], flags: &str) -> Option<(String, Vec<i64>)> {
        pattern(parts, flags).map(|(of, numbers): (Written, _)| (of.text, numbers))
    }

    /// Each as the plan of Kusto has it, but for how a class is spelt.
    #[test]
    fn the_expression_is_kustos() {
        let s = || column(Type::Str);
        for (parts, flags, of, numbers) in [
            (vec![text("a"), s()], "", "a(.*)", vec![1]),
            (
                vec![text("a|b"), s(), Piece::Skip, text("c"), s()],
                "sU",
                "(?sU)a|b(.*).*?c(.*)",
                vec![1, 2],
            ),
            (
                vec![text("a="), column(Type::Long), Piece::Skip],
                "",
                r"a=\s*([-+]?\d+)\s*.*?",
                vec![1],
            ),
            (
                vec![
                    text("(a)(?:b)(?P<k>c)"),
                    s(),
                    text("(d)"),
                    column(Type::Real),
                    text("e"),
                    s(),
                ],
                "",
                r"(a)(?:b)(?P<k>c)(.*)(d)\s*([-+]?\d+(?:\.\d+)?)\s*e(.*)",
                vec![3, 5, 6],
            ),
            (
                vec![column(Type::Bool), text("b"), column(Type::Time)],
                "",
                r"\s*((?i)true|false)\s*b\s*(.*)\s*",
                vec![1, 2],
            ),
        ] {
            assert_eq!(made(&parts, flags), Some((of.to_owned(), numbers)));
        }
    }

    #[test]
    fn what_kusto_refuses_or_counts_otherwise_is_not_written() {
        let parts = [text("a"), column(Type::Str)];
        for flags in ["z", "I", "i-s", " "] {
            assert!(made(&parts, flags).is_none(), "{flags}");
        }
        for parts in [
            [text("("), column(Type::Str), text(")")],
            [text("a"), column(Type::Span), text("b")],
            [text("a"), column(Type::Str), Piece::Unread],
        ] {
            assert!(made(&parts, "").is_none());
        }
    }

    #[test]
    fn the_flag_i_is_the_letter_case_and_not_in_the_text() {
        let parts = [text("a"), column(Type::Str)];
        let of = |flags: &str| pattern(&parts, flags).map(|(of, _)| (of.case, of.text));
        assert!(matches!(of(""), Some((Case::Exact, text)) if text == "a(.*)"));
        assert!(matches!(of("i"), Some((Case::Simple, text)) if text == "a(.*)"));
        assert!(matches!(of("is"), Some((Case::Simple, text)) if text == "(?s)a(.*)"));
    }

    /// A value that is not of its type is no match of its row, and a name that is there twice
    /// is a box of the stage.
    #[test]
    fn a_typed_column_is_a_part_of_the_test() {
        let module = |stage: &str| {
            let query = format!("datatable(s:string)['a=1,b=2'] | {stage}");
            lower(&query, Dialect::Sentinel).unwrap().module.write()
        };
        let texts = module("parse kind=regex s with 'a=' a ',b=' b");
        let typed = module("parse kind=regex s with 'a=' a:long ',b=' b");
        assert!(!texts.contains("\"all\""), "{texts}");
        assert!(typed.contains("\"all\""), "{typed}");
        assert!(!typed.contains("\"box\":\"parse"), "{typed}");
        let twice = module("parse-where kind=regex s with 'a=' a ',b=' a");
        assert!(twice.contains("\"box\":\"parse-where\""), "{twice}");
    }
}
