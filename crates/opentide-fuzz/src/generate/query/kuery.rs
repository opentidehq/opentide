//! Kibana KQL queries (#2771): field queries over ECS's fields. A value, a
//! phrase, a wildcard, a list (`field: (a or b)`), an existence test
//! (`field: *`), a range (`field > 5`), a nested query (`field: { sub: x }`),
//! joined by `and`, `or` and `not`, with parentheses.
//!
//! About one query in twelve has a slip (a dangling `and`, an unclosed
//! parenthesis or quote, a field with no value): the queries that reach the
//! parser's recovery.

use arbitrary::Unstructured;

use super::fieldcat::{self, Kind};
use super::fieldquery::{Cx, Slip, Spelling};
use crate::choose;
use crate::generate::Draw;

const SPELLING: Spelling = Spelling {
    joins: &[(6, " and "), (3, " or "), (1, " AND "), (1, " OR ")],
    nots: &["not ", "NOT "],
};

/// A query drawn from `u`.
pub fn query(u: &mut Unstructured<'_>) -> String {
    drawn(u).0
}

/// A query drawn from `u`, and whether it was drawn a slip: one drawn none is a
/// query Kibana's grammar accepts, and the `kuery` target holds it to that.
pub fn drawn(u: &mut Unstructured<'_>) -> (String, bool) {
    let mut cx = Cx::new(Draw::new(u), 3);
    let slipped = cx.slips.pending();
    // What Kibana's KQL escapes: its operators' characters.
    cx.escapes = &["\\:", "\\(", "\\*", "\\\\"];
    (cx.expression(&SPELLING, &mut term), slipped)
}

/// One of ECS's fields, as a name and a kind.
fn field(cx: &mut Cx<'_, '_>) -> (String, Kind) {
    cx.field(fieldcat::ecs()).map_or_else(
        || ("message".to_owned(), Kind::Text),
        |f| (f.name.clone(), f.kind),
    )
}

/// What follows `field:` for a field of `kind`.
fn value(cx: &mut Cx<'_, '_>, kind: Kind) -> String {
    choose!(cx.d;
        8 => cx.plain_value(kind),
        3 => cx.phrase(),
        2 => cx.wildcard(),
        else 1 => "*".to_owned(),
    )
}

fn term(cx: &mut Cx<'_, '_>) -> String {
    let (name, kind) = field(cx);
    choose!(cx.d;
        10 => match_value(cx, &name, kind),
        3 => list(cx, &name, kind),
        3 => range(cx, &name, kind),
        // Whether the field exists.
        2 => format!("{name}: *"),
        1 => nested(cx, &name),
        // A value with no field, searched in the default fields.
        1 => cx.word().to_owned(),
        else 1 => cx.phrase(),
    )
}

/// `field: value`, or `field:` for the slip that drops the value.
fn match_value(cx: &mut Cx<'_, '_>, name: &str, kind: Kind) -> String {
    if cx.slips.take(Slip::NoValue) {
        return format!("{name}:");
    }
    let v = value(cx, kind);
    format!("{name}: {v}")
}

/// A list of values: `field: (a or not b)`.
fn list(cx: &mut Cx<'_, '_>, name: &str, kind: Kind) -> String {
    let count = 2 + cx.d.below(2);
    let values: Vec<String> = (0..count)
        .map(|_| {
            let negated = cx.d.chance(1, 4);
            let v = cx.plain_value(kind);
            if negated { format!("not {v}") } else { v }
        })
        .collect();
    let join = *cx.d.pick_ref(&[" or ", " and ", " OR "]);
    format!("{name}: ({})", values.join(join))
}

/// A range, for the fields that have an order; a plain value for the others.
fn range(cx: &mut Cx<'_, '_>, name: &str, kind: Kind) -> String {
    if !matches!(kind, Kind::Number | Kind::Date) {
        let v = cx.plain_value(kind);
        return format!("{name}: {v}");
    }
    let op = *cx.d.pick_ref(&[">", ">=", "<", "<="]);
    let v = cx.plain_value(kind);
    let v = if kind == Kind::Date { cx.quoted(&v) } else { v };
    format!("{name} {op} {v}")
}

/// A nested query: `field: { sub: x }`.
fn nested(cx: &mut Cx<'_, '_>, name: &str) -> String {
    let (inner, inner_kind) = field(cx);
    let v = cx.plain_value(inner_kind);
    format!("{name}: {{ {inner}: {v} }}")
}

#[cfg(test)]
mod tests {
    use arbitrary::Unstructured;

    use super::super::fieldquery::Cx;
    use super::super::tests::buffers;
    use super::{Draw, Kind, list, range};

    /// A list holds two or three values, and both counts are written.
    #[test]
    fn a_list_holds_two_or_three_values() {
        let mut separators = std::collections::BTreeSet::new();
        for bytes in buffers(300, 0x2771_0000_0006) {
            let mut u = Unstructured::new(&bytes);
            let mut cx = Cx::new(Draw::new(&mut u), 3);
            let text = list(&mut cx, "f", Kind::Number);
            let inner = text.strip_prefix("f: (").and_then(|t| t.strip_suffix(')'));
            let inner = inner.unwrap_or_else(|| panic!("{text}"));
            // The values are numbers and `not` numbers: they hold none of the joins.
            let joins = [" or ", " and ", " OR "]
                .iter()
                .map(|join| inner.matches(join).count())
                .max()
                .unwrap_or_default();
            separators.insert(joins);
        }
        assert_eq!(separators, std::collections::BTreeSet::from([1, 2]));
    }

    /// A range of dates quotes its bound; a range of numbers does not.
    #[test]
    fn a_date_bound_is_quoted_and_a_number_bound_is_not() {
        let mut u = Unstructured::new(&[0; 64]);
        let mut cx = Cx::new(Draw::new(&mut u), 3);
        let date = range(&mut cx, "f", Kind::Date);
        assert!(date.starts_with("f > \""), "{date}");
        assert!(date.ends_with('"'), "{date}");
        let number = range(&mut cx, "f", Kind::Number);
        assert!(
            number.starts_with("f > ") && !number.contains('"'),
            "{number}"
        );
    }

    /// A draw says whether it was drawn a slip: about one in twelve is, every draw that
    /// does not parse is one, and the clean ones parse (`targets::lang::clean`).
    #[test]
    fn a_draw_says_whether_it_has_a_slip() {
        let (mut slipped, mut broken) = (0usize, 0usize);
        let draws = buffers(1_000, 0x3604_0000_0001);
        for bytes in &draws {
            let (text, slip) = super::drawn(&mut Unstructured::new(bytes));
            assert_eq!(text, super::query(&mut Unstructured::new(bytes)));
            let parses = opentide_kuery::parse_tree(&text) == 0;
            assert!(slip || parses, "a clean draw that does not parse: {text}");
            slipped += usize::from(slip);
            broken += usize::from(!parses);
        }
        assert!((40..=130).contains(&slipped), "{slipped} of 1,000 slipped");
        assert!(
            broken * 2 > slipped,
            "{broken} of {slipped} slips break the parse"
        );
    }

    /// Every alternative of every `choose!` of this file, and of the field
    /// queries' shared `fieldquery.rs`, is written (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("kuery.rs"),
            0x81cb_5e4c_12b0_cb03,
            |written| {
                for bytes in buffers(3_000, 0x2771_0000_0002) {
                    written.add(&super::query(&mut Unstructured::new(&bytes)));
                }
            },
        );
    }
}
