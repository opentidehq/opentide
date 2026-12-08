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
            (1, 9),
            (1, 10),
            (1, 11),
            (1, 12),
            (2, 13),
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
        8 => cx.phrase(),
        // Every event.
        9 => "*:*".to_owned(),
        // A value in any attribute.
        10 => {
            let v = cx.plain_value(Kind::Text);
            format!("*:{v}")
        }
        // A quoted attribute name (Observability Pipelines).
        11 => {
            let quoted = cx.quoted(name.trim_start_matches('@'));
            let v = cx.plain_value(kind);
            format!("{quoted}:{v}")
        }
        // A calculated field.
        12 => {
            let field = cx.word();
            let v = cx.plain_value(Kind::Number);
            format!("#{field}:{v}")
        }
        _ => cidr(cx),
    }
}

/// `CIDR(@network.client.ip, 10.0.0.0/8, fc00::/7)`: an attribute that holds
/// an address, then one to three blocks.
fn cidr(cx: &mut Cx<'_, '_>) -> String {
    let addresses: Vec<&fieldcat::Field> = fieldcat::datadog()
        .iter()
        .filter(|f| f.kind == Kind::Ip)
        .collect();
    let name = if addresses.is_empty() {
        "@network.client.ip".to_owned()
    } else {
        cx.d.pick_ref(&addresses).name.clone()
    };
    let count = 1 + cx.d.below(3);
    let blocks: Vec<String> = (0..count)
        .map(|_| match cx.d.below(3) {
            0 => format!("{}/{}", cx.ip(), 8 + cx.d.below(24)),
            1 => format!("fc{:02x}::/{}", cx.d.below(256), 7 + cx.d.below(9)),
            _ => format!("2001:db8:{:x}::/{}", cx.d.below(4096), 32 + cx.d.below(32)),
        })
        .collect();
    format!("CIDR({name}, {})", blocks.join(", "))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(seed: u32) -> String {
        let bytes: Vec<u8> = (0..256u32)
            .flat_map(|i| (seed.wrapping_mul(2_654_435_761).wrapping_add(i * 977)).to_le_bytes())
            .collect();
        query(&mut Unstructured::new(&bytes))
    }

    #[test]
    fn a_bare_word_with_no_attribute_is_generated() {
        let found = (0..4000)
            .map(run)
            .any(|q| !q.is_empty() && q.chars().all(|c| c.is_ascii_lowercase()));
        assert!(found, "no query was a bare word");
    }

    #[test]
    fn cidr_has_one_to_three_blocks_and_all_counts_occur() {
        let mut seen = [false; 4];
        let (mut v4, mut fc, mut doc) = (false, false, false);
        let ip_names: Vec<&str> = fieldcat::datadog()
            .iter()
            .filter(|f| f.kind == Kind::Ip)
            .map(|f| f.name.as_str())
            .collect();
        for seed in 0..2000u32 {
            let bytes: Vec<u8> = (0..64u32)
                .flat_map(|i| seed.wrapping_mul(40_503).wrapping_add(i * 31).to_le_bytes())
                .collect();
            let mut u = Unstructured::new(&bytes);
            let mut cx = Cx::new(Draw::new(&mut u), 3);
            let out = cidr(&mut cx);
            let inner = out
                .strip_prefix("CIDR(")
                .and_then(|s| s.strip_suffix(')'))
                .unwrap_or_else(|| panic!("{out}"));
            let blocks: Vec<&str> = inner.split(", ").skip(1).collect();
            assert!((1..=3).contains(&blocks.len()), "{out}");
            assert!(blocks.iter().all(|b| b.contains('/')), "{out}");
            seen[blocks.len()] = true;
            let name = inner.split(", ").next().unwrap_or_default();
            if ip_names.is_empty() {
                assert_eq!(name, "@network.client.ip", "{out}");
            } else {
                assert!(ip_names.contains(&name), "{out}");
            }
            for b in &blocks {
                v4 |= b.starts_with(|c: char| c.is_ascii_digit()) && b.contains('.');
                fc |= b.starts_with("fc");
                doc |= b.starts_with("2001:db8:");
            }
        }
        assert_eq!(seen, [false, true, true, true]);
        assert!(v4 && fc && doc, "v4={v4} fc={fc} doc={doc}");
    }
}
