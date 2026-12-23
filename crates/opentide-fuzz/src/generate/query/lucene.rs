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
    drawn(u, platform).0
}

/// A query drawn from `u` for `platform`, and whether it was drawn a slip
/// (drawn first, whatever the platform): one drawn none is a query Lucene's
/// grammar accepts, and the `lucene` target holds it to that.
pub fn drawn(u: &mut Unstructured<'_>, platform: &str) -> (String, bool) {
    drawn_from(Draw::new(u), platform)
}

/// [`drawn`] from choices another generator has begun to read (ES|QL's
/// `QSTR("…")`).
pub fn drawn_from(d: Draw<'_, '_>, platform: &str) -> (String, bool) {
    let catalog = fields(platform);
    let mut cx = Cx::new(d, 3);
    let slipped = cx.slips.pending();
    (
        cx.expression(&SPELLING, &mut |cx| term(cx, catalog)),
        slipped,
    )
}

/// A range's bound: a value of `kind`, or `*`. A bound runs to the next space,
/// escaped or not (Lucene's `RANGE_GOOP`), so a value's escaped space is an
/// escaped `-` there.
fn bound(cx: &mut Cx<'_, '_>, kind: Kind) -> String {
    if cx.d.chance(1, 6) {
        "*".to_owned()
    } else {
        cx.plain_value(kind).replace("\\ ", "\\-")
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
    use std::collections::BTreeSet;

    use arbitrary::Unstructured;

    use super::super::fieldquery::Cx;
    use super::super::tests::buffers;
    use super::{Draw, Kind, boosted, list, proximity};

    /// The numbers a term ends in, over many draws: its text after `last`.
    fn endings(write: impl Fn(&mut Cx<'_, '_>) -> String, last: char) -> BTreeSet<usize> {
        buffers(400, 0x2771_0000_0007)
            .iter()
            .map(|bytes| {
                let mut u = Unstructured::new(bytes);
                let text = write(&mut Cx::new(Draw::new(&mut u), 3));
                let number = text.rsplit(last).next().unwrap_or_default().to_owned();
                number.parse().unwrap_or_else(|_| panic!("{text}"))
            })
            .collect()
    }

    #[test]
    fn a_proximity_is_one_to_five_words() {
        let slops = endings(|cx| proximity(cx, "f"), '~');
        assert_eq!(slops, BTreeSet::from([1, 2, 3, 4, 5]));
    }

    #[test]
    fn a_boost_is_one_to_nine() {
        let boosts = endings(|cx| boosted(cx, "f", Kind::Number), '^');
        assert_eq!(boosts, (1..=9).collect::<BTreeSet<usize>>());
    }

    /// A list holds two or three values, and both counts are written.
    #[test]
    fn a_list_holds_two_or_three_values() {
        let mut counts = BTreeSet::new();
        for bytes in buffers(300, 0x2771_0000_0008) {
            let mut u = Unstructured::new(&bytes);
            let mut cx = Cx::new(Draw::new(&mut u), 3);
            let text = list(&mut cx, "f", Kind::Number);
            let inner = text.strip_prefix("f:(").and_then(|t| t.strip_suffix(')'));
            let inner = inner.unwrap_or_else(|| panic!("{text}"));
            // The values are numbers: a space only ever joins, with or without a word.
            counts.insert(
                inner
                    .split(' ')
                    .filter(|part| !matches!(*part, "OR" | "AND"))
                    .count(),
            );
        }
        assert_eq!(counts, BTreeSet::from([2, 3]));
    }

    /// Every alternative of every `choose!` of this file is written, for every
    /// dialect (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("lucene.rs"),
            0x6e58_c44b_4352_a0be,
            |written| {
                for platform in ["", "elastic", "carbon_black_cloud", "graylog"] {
                    for bytes in buffers(2_000, 0x2771_0000_0003) {
                        written.add(&super::query(&mut Unstructured::new(&bytes), platform));
                    }
                }
            },
        );
    }
}
