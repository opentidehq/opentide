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

use super::fieldcat::{self, Field, Kind};
use super::fieldquery::{Cx, Slip, Spelling};
use crate::choose;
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
    choose!(cx.d;
        10 => match_value(cx, &name, kind),
        3 => format!("{name}:{}", cx.phrase()),
        3 => format!("{name}:{}", cx.wildcard()),
        4 => range(cx, &name, kind),
        1 => comparison(cx, &name, kind),
        1 => regular_expression(cx, &name),
        1 => fuzzy(cx, &name),
        1 => proximity(cx, &name),
        1 => boosted(cx, &name, kind),
        // Whether the field exists.
        1 => format!("_exists_:{name}"),
        2 => list(cx, &name, kind),
        // A value with no field.
        1 => cx.word().to_owned(),
        else 1 => cx.phrase(),
    )
}

/// `field:value`, or `field:` for the slip that drops the value.
fn match_value(cx: &mut Cx<'_, '_>, name: &str, kind: Kind) -> String {
    if cx.slips.take(Slip::NoValue) {
        return format!("{name}:");
    }
    let v = cx.plain_value(kind);
    format!("{name}:{v}")
}

/// A range: `field:[a TO b}`.
fn range(cx: &mut Cx<'_, '_>, name: &str, kind: Kind) -> String {
    let open = *cx.d.pick_ref(&['[', '{']);
    let close = *cx.d.pick_ref(&[']', '}']);
    let (low, high) = (bound(cx, kind), bound(cx, kind));
    format!("{name}:{open}{low} TO {high}{close}")
}

/// A comparison, for the fields that have an order; a number for the others.
fn comparison(cx: &mut Cx<'_, '_>, name: &str, kind: Kind) -> String {
    let op = *cx.d.pick_ref(&[">", ">=", "<", "<="]);
    let v = cx.plain_value(if matches!(kind, Kind::Number | Kind::Date) {
        kind
    } else {
        Kind::Number
    });
    format!("{name}:{op}{v}")
}

/// A regular expression: `field:/word.*/`.
fn regular_expression(cx: &mut Cx<'_, '_>, name: &str) -> String {
    let w = cx.word();
    let style = *cx.d.pick_ref(&[".*", "[a-z]+", "(a|b)", "\\\\d{2}"]);
    format!("{name}:/{w}{style}/")
}

/// A fuzzy term: `field:word~1`.
fn fuzzy(cx: &mut Cx<'_, '_>, name: &str) -> String {
    let w = cx.word();
    let edits = cx.d.below(3);
    format!("{name}:{w}~{edits}")
}

/// A phrase with a proximity: `field:"a b"~3`.
fn proximity(cx: &mut Cx<'_, '_>, name: &str) -> String {
    let text = cx.d.name();
    let slop = 1 + cx.d.below(5);
    format!("{name}:\"{text}\"~{slop}")
}

/// A boosted term: `field:value^4`.
fn boosted(cx: &mut Cx<'_, '_>, name: &str, kind: Kind) -> String {
    let v = cx.plain_value(kind);
    let boost = 1 + cx.d.below(9);
    format!("{name}:{v}^{boost}")
}

/// A list of values: `field:(a OR b)`.
fn list(cx: &mut Cx<'_, '_>, name: &str, kind: Kind) -> String {
    let count = 2 + cx.d.below(2);
    let values: Vec<String> = (0..count).map(|_| cx.plain_value(kind)).collect();
    let join = *cx.d.pick_ref(&[" OR ", " AND ", " "]);
    format!("{name}:({})", values.join(join))
}

#[cfg(test)]
mod tests {
    use arbitrary::Unstructured;

    use super::super::tests::buffers;

    /// Every alternative of every `choose!` of this file is written, for every
    /// dialect (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("lucene.rs"),
            || {
                for platform in ["", "elastic", "carbon_black_cloud", "graylog"] {
                    for bytes in buffers(2_000, 0x2771_0000_0003) {
                        let _ = super::query(&mut Unstructured::new(&bytes), platform);
                    }
                }
            },
        );
    }
}
