//! Datadog search syntax (#2771): attribute queries over the reserved and the
//! standard attributes of the catalog (`host:web*`, `@http.status_code:>=500`,
//! `@network.client.ip:10.0.0.1`), values, phrases, wildcards, ranges
//! (`[a TO b]`, `>5`), lists (`status:(error OR warn)`), existence tests, and
//! `AND`, `OR`, `NOT` and `-`, with parentheses.
//!
//! About one query in twelve has a slip (a dangling operator, an unclosed
//! parenthesis or quote, an attribute with no value).

use arbitrary::Unstructured;

use super::fieldcat::{self, Kind};
use super::fieldquery::{Cx, Slip, Spelling};
use crate::choose;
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
    drawn(u).0
}

/// A query drawn from `u`, and whether it was drawn a slip: one drawn none is a
/// query Datadog's grammar accepts, and the `datadog` target holds it to that.
pub fn drawn(u: &mut Unstructured<'_>) -> (String, bool) {
    let mut cx = Cx::new(Draw::new(u), 3);
    let slipped = cx.slips.pending();
    (cx.expression(&SPELLING, &mut term), slipped)
}

fn term(cx: &mut Cx<'_, '_>) -> String {
    let (name, kind) = cx.field(fieldcat::datadog()).map_or_else(
        || ("host".to_owned(), Kind::Text),
        |f| (f.name.clone(), f.kind),
    );
    choose!(cx.d;
        10 => match_value(cx, &name, kind),
        3 => format!("{name}:{}", cx.phrase()),
        3 => format!("{name}:{}", cx.wildcard()),
        3 => range(cx, &name),
        2 => comparison(cx, &name),
        2 => list(cx, &name, kind),
        // Whether the attribute is there.
        1 => format!("{name}:*"),
        // A word, and a phrase, with no attribute.
        1 => cx.word().to_owned(),
        1 => cx.phrase(),
        // Every event.
        1 => "*:*".to_owned(),
        // A value in any attribute.
        1 => format!("*:{}", cx.plain_value(Kind::Text)),
        // A quoted attribute name (Observability Pipelines).
        1 => quoted_name(cx, &name, kind),
        // A calculated field.
        1 => calculated(cx),
        else 2 => cidr(cx),
    )
}

/// `attribute:value`, or `attribute:` for the slip that drops the value.
fn match_value(cx: &mut Cx<'_, '_>, name: &str, kind: Kind) -> String {
    if cx.slips.take(Slip::NoValue) {
        return format!("{name}:");
    }
    let v = cx.plain_value(kind);
    format!("{name}:{v}")
}

/// A range: `attribute:[1 TO 5}`.
fn range(cx: &mut Cx<'_, '_>, name: &str) -> String {
    let open = *cx.d.pick_ref(&['[', '{']);
    let close = *cx.d.pick_ref(&[']', '}']);
    let low = cx.plain_value(Kind::Number);
    let high = cx.plain_value(Kind::Number);
    format!("{name}:{open}{low} TO {high}{close}")
}

/// A comparison: `attribute:>=5`.
fn comparison(cx: &mut Cx<'_, '_>, name: &str) -> String {
    let op = *cx.d.pick_ref(&[">", ">=", "<", "<="]);
    let v = cx.plain_value(Kind::Number);
    format!("{name}:{op}{v}")
}

/// A list of values: `attribute:(a OR b)`.
fn list(cx: &mut Cx<'_, '_>, name: &str, kind: Kind) -> String {
    let count = 2 + cx.d.below(2);
    let values: Vec<String> = (0..count).map(|_| cx.plain_value(kind)).collect();
    let join = *cx.d.pick_ref(&[" OR ", " AND ", " "]);
    format!("{name}:({})", values.join(join))
}

/// A quoted attribute name, without its `@`: `"http.status_code":200`.
fn quoted_name(cx: &mut Cx<'_, '_>, name: &str, kind: Kind) -> String {
    let quoted = cx.quoted(name.trim_start_matches('@'));
    let v = cx.plain_value(kind);
    format!("{quoted}:{v}")
}

/// A calculated field: `#word:5`.
fn calculated(cx: &mut Cx<'_, '_>) -> String {
    let field = cx.word();
    let v = cx.plain_value(Kind::Number);
    format!("#{field}:{v}")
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
        .map(|_| {
            choose!(cx.d;
                1 => format!("{}/{}", cx.ip(), 8 + cx.d.below(24)),
                1 => format!("fc{:02x}::/{}", cx.d.below(256), 7 + cx.d.below(9)),
                else 1 => format!("2001:db8:{:x}::/{}", cx.d.below(4096), 32 + cx.d.below(32)),
            )
        })
        .collect();
    format!("CIDR({name}, {})", blocks.join(", "))
}

#[cfg(test)]
mod tests {
    use super::*;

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

    /// Every alternative of every `choose!` of this file is written
    /// (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("datadog.rs"),
            0xefd9_b9b7_f848_4bc7,
            |written| {
                for bytes in super::super::tests::buffers(3_000, 0x2771_0000_0004) {
                    written.add(&query(&mut Unstructured::new(&bytes)));
                }
            },
        );
    }
}
