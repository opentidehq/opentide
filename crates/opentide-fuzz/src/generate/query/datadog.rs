//! Datadog search syntax (#2771): attribute queries over the reserved and the
//! standard attributes of the catalog (`host:web*`, `@http.status_code:>=500`,
//! `@network.client.ip:10.0.0.1`), values, phrases, wildcards, ranges
//! (`[a TO b]`, `>5`), lists (`status:(error OR warn)`), existence tests, and
//! `AND`, `OR`, `NOT` and `-`, with parentheses.
//!
//! About one query in twelve has a slip (a dangling operator, an unclosed
//! parenthesis or quote, an attribute with no value).

use arbitrary::Unstructured;

use super::combine::weighted;
use super::fieldcat::{self, Kind};
use super::fieldquery::{Cx, Slip, Spelling};
use crate::generate::Draw;

const SPELLING: Spelling = Spelling {
    joins: &[
        (5, " AND "),
        (3, " OR "),
        (4, " "),
        (1, " and "),
        (1, " or "),
    ],
    nots: &["NOT ", "-", "-", "not "],
};

/// A query drawn from `u`.
pub fn query(u: &mut Unstructured<'_>) -> String {
    let mut cx = Cx::new(Draw::new(u), 3);
    cx.expression(&SPELLING, &mut term)
}

fn term(cx: &mut Cx<'_, '_>) -> String {
    let (name, kind) = cx.field(fieldcat::datadog()).map_or_else(
        || ("host".to_owned(), Kind::Text),
        |f| (f.name.clone(), f.kind),
    );
    match *weighted(
        &mut cx.d,
        &[
            (10, 0),
            (3, 1),
            (3, 2),
            (3, 3),
            (2, 4),
            (2, 5),
            (1, 6),
            (1, 7),
            (1, 8),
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
            let low = cx.plain_value(Kind::Number);
            let high = cx.plain_value(Kind::Number);
            format!("{name}:{open}{low} TO {high}{close}")
        }
        // A comparison.
        4 => {
            let op = *cx.d.pick_ref(&[">", ">=", "<", "<="]);
            let v = cx.plain_value(Kind::Number);
            format!("{name}:{op}{v}")
        }
        // A list of values.
        5 => {
            let count = 2 + cx.d.below(2);
            let values: Vec<String> = (0..count).map(|_| cx.plain_value(kind)).collect();
            let join = *cx.d.pick_ref(&[" OR ", " AND ", " "]);
            format!("{name}:({})", values.join(join))
        }
        // Whether the attribute is there.
        6 => format!("{name}:*"),
        // A word, and a phrase, with no attribute.
        7 => cx.word().to_owned(),
        _ => cx.phrase(),
    }
}
