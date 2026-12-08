//! Kibana KQL queries (#2771): field queries over ECS's fields. A value, a
//! phrase, a wildcard, a list (`field: (a or b)`), an existence test
//! (`field: *`), a range (`field > 5`), a nested query (`field: { sub: x }`),
//! joined by `and`, `or` and `not`, with parentheses.
//!
//! About one query in twelve has a slip (a dangling `and`, an unclosed
//! parenthesis or quote, a field with no value): the queries that reach the
//! parser's recovery.

use arbitrary::Unstructured;

use super::combine::weighted;
use super::fieldcat::{self, Kind};
use super::fieldquery::{Cx, Slip, Spelling};
use crate::generate::Draw;

const SPELLING: Spelling = Spelling {
    joins: &[(6, " and "), (3, " or "), (1, " AND "), (1, " OR ")],
    nots: &["not ", "NOT "],
};

/// A query drawn from `u`.
pub fn query(u: &mut Unstructured<'_>) -> String {
    let mut cx = Cx::new(Draw::new(u), 3);
    // What Kibana's KQL escapes: its operators' characters.
    cx.escapes = &["\\:", "\\(", "\\*", "\\\\"];
    cx.expression(&SPELLING, &mut term)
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
    match *weighted(&mut cx.d, &[(8, 0), (3, 1), (2, 2), (1, 3)]) {
        0 => cx.plain_value(kind),
        1 => cx.phrase(),
        2 => cx.wildcard(),
        _ => "*".to_owned(),
    }
}

fn term(cx: &mut Cx<'_, '_>) -> String {
    let (name, kind) = field(cx);
    match *weighted(
        &mut cx.d,
        &[(10, 0), (3, 1), (3, 2), (2, 3), (1, 4), (1, 5), (1, 6)],
    ) {
        0 => {
            if cx.slips.take(Slip::NoValue) {
                return format!("{name}:");
            }
            let v = value(cx, kind);
            format!("{name}: {v}")
        }
        // A list of values.
        1 => {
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
        // A range, for the fields that have an order.
        2 => {
            if !matches!(kind, Kind::Number | Kind::Date) {
                let v = cx.plain_value(kind);
                return format!("{name}: {v}");
            }
            let op = *cx.d.pick_ref(&[">", ">=", "<", "<="]);
            let v = cx.plain_value(kind);
            let v = if kind == Kind::Date { cx.quoted(&v) } else { v };
            format!("{name} {op} {v}")
        }
        // Whether the field exists.
        3 => format!("{name}: *"),
        // A nested query.
        4 => {
            let (inner, inner_kind) = field(cx);
            let v = cx.plain_value(inner_kind);
            format!("{name}: {{ {inner}: {v} }}")
        }
        // A value with no field, searched in the default fields.
        5 => cx.word().to_owned(),
        _ => cx.phrase(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_bare_word_with_no_field_is_generated() {
        let found = (0..4000u32).any(|seed| {
            let bytes: Vec<u8> = (0..256u32)
                .flat_map(|i| {
                    seed.wrapping_mul(2_654_435_761)
                        .wrapping_add(i * 977)
                        .to_le_bytes()
                })
                .collect();
            let q = query(&mut Unstructured::new(&bytes));
            !q.is_empty() && q.chars().all(|c| c.is_ascii_lowercase())
        });
        assert!(found, "no query was a bare word");
    }
}
