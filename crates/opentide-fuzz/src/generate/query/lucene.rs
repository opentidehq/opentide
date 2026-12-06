//! Lucene queries in three dialects (#2771), chosen by the platform of the
//! setting: Elastic's `query_string` over ECS's fields, Carbon Black Cloud's
//! process search over its catalog, Graylog's over its message fields. Terms:
//! `field:value`, phrases, wildcards, ranges (`[a TO b]`, `{a TO *]`, `>5`),
//! regular expressions, fuzzy terms, proximity, boosts, `_exists_`, lists, and
//! the `+`, `-`, `!`, `AND`, `OR` and `NOT` operators, with parentheses.
//!
//! About one query in twelve has a slip (a dangling operator, an unclosed
//! parenthesis or quote, a field with no value).

use arbitrary::Unstructured;

use super::combine::weighted;
use super::fieldcat::{self, Field, Kind};
use super::fieldquery::{Cx, Slip, Spelling};
use crate::generate::Draw;

const SPELLING: Spelling = Spelling {
    joins: &[
        (5, " AND "),
        (3, " OR "),
        (4, " "),
        (1, " && "),
        (1, " || "),
    ],
    nots: &["NOT ", "-", "!", "+"],
};

/// The fields of the dialect a platform (`""`, `elastic`, `carbon_black_cloud`,
/// `graylog`) names.
fn fields(platform: &str) -> &'static [Field] {
    match platform {
        "carbon_black_cloud" => fieldcat::carbon_black(),
        "graylog" => fieldcat::graylog(),
        _ => fieldcat::ecs(),
    }
}

/// A query drawn from `u` for `platform`.
pub fn query(u: &mut Unstructured<'_>, platform: &str) -> String {
    let catalog = fields(platform);
    let mut cx = Cx::new(Draw::new(u), 3);
    cx.expression(&SPELLING, &mut |cx| term(cx, catalog))
}

/// A range's bound: a value of `kind`, or `*`.
fn bound(cx: &mut Cx<'_, '_>, kind: Kind) -> String {
    if cx.d.chance(1, 6) {
        "*".to_owned()
    } else {
        cx.plain_value(kind)
    }
}

fn term(cx: &mut Cx<'_, '_>, catalog: &[Field]) -> String {
    let (name, kind) = cx.field(catalog).map_or_else(
        || ("message".to_owned(), Kind::Text),
        |f| (f.name.clone(), f.kind),
    );
    match *weighted(
        &mut cx.d,
        &[
            (10, 0),
            (3, 1),
            (3, 2),
            (4, 3),
            (1, 4),
            (1, 5),
            (1, 6),
            (1, 7),
            (1, 8),
            (1, 9),
            (2, 10),
            (1, 11),
            (1, 12),
        ],
    ) {
        0 => {
            if cx.slips.take(Slip::NoValue) {
                return format!("{name}:");
            }
            let v = cx.plain_value(kind);
            format!("{name}:{v}")
        }
        // A phrase.
        1 => {
            let p = cx.phrase();
            format!("{name}:{p}")
        }
        // A wildcard.
        2 => {
            let w = cx.wildcard();
            format!("{name}:{w}")
        }
        // A range.
        3 => {
            let open = *cx.d.pick_ref(&['[', '{']);
            let close = *cx.d.pick_ref(&[']', '}']);
            let (low, high) = (bound(cx, kind), bound(cx, kind));
            format!("{name}:{open}{low} TO {high}{close}")
        }
        // A comparison, for the fields that have an order.
        4 => {
            let op = *cx.d.pick_ref(&[">", ">=", "<", "<="]);
            let v = cx.plain_value(if matches!(kind, Kind::Number | Kind::Date) {
                kind
            } else {
                Kind::Number
            });
            format!("{name}:{op}{v}")
        }
        // A regular expression.
        5 => {
            let w = cx.word();
            let style = *cx.d.pick_ref(&[".*", "[a-z]+", "(a|b)", "\\\\d{2}"]);
            format!("{name}:/{w}{style}/")
        }
        // A fuzzy term.
        6 => {
            let w = cx.word();
            let edits = cx.d.below(3);
            format!("{name}:{w}~{edits}")
        }
        // A phrase with a proximity.
        7 => {
            let text = cx.d.name();
            let slop = 1 + cx.d.below(5);
            format!("{name}:\"{text}\"~{slop}")
        }
        // A boosted term.
        8 => {
            let v = cx.plain_value(kind);
            let boost = 1 + cx.d.below(9);
            format!("{name}:{v}^{boost}")
        }
        // Whether the field exists.
        9 => format!("_exists_:{name}"),
        // A list of values.
        10 => {
            let count = 2 + cx.d.below(2);
            let values: Vec<String> = (0..count).map(|_| cx.plain_value(kind)).collect();
            let join = *cx.d.pick_ref(&[" OR ", " AND ", " "]);
            format!("{name}:({})", values.join(join))
        }
        // A value with no field.
        11 => cx.word().to_owned(),
        _ => cx.phrase(),
    }
}
