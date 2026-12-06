//! Exabeam Query Language (#2772): field conditions (`user:"joe"`, `bytes_in > 1000`,
//! `dest_port:(139, 445)`, `user IN "Privileged Accounts"`, `process_command_line:RGXi("...")`),
//! ranges (`count:[1 TO 5]`, and the time windows rules use: `time:[2026-11-01T00:00:00Z TO *]`),
//! `AND`, `OR`, `NOT` and groups, free text, and the `SELECT ... WHERE ... GROUP-BY ...
//! ORDER-BY ... LIMIT` statement, drawn with the fields, the activity types and the
//! outcomes of the engine's catalog.
//!
//! About one query in nine has a [`Flaw`]: a function with no argument, a field the
//! catalog does not have, an empty list.

use std::sync::OnceLock;

use arbitrary::Unstructured;
use opentide_exabeam::catalog::Catalog;

use super::combine::{Depth, Flaw, Flaws, length, weighted};
use crate::generate::Draw;

/// How many queries in a hundred have a flaw.
const FLAW_PERCENT: u8 = 11;

/// What the generator reads of the catalog, once.
struct Names {
    fields: Vec<String>,
    activities: Vec<String>,
    outcomes: Vec<String>,
}

fn names() -> &'static Names {
    static NAMES: OnceLock<Names> = OnceLock::new();
    NAMES.get_or_init(|| {
        let catalog = Catalog::cached();
        let plain = |name: &&String| {
            !name.is_empty()
                && name
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.'))
        };
        Names {
            fields: catalog
                .fields
                .iter()
                .map(|f| f.name.clone())
                .filter(|n| plain(&n))
                .collect(),
            activities: catalog
                .activity_types
                .iter()
                .map(|a| a.name.clone())
                .collect(),
            outcomes: catalog.outcomes.clone(),
        }
    })
}

/// A query drawn from `u`.
pub fn query(u: &mut Unstructured<'_>) -> String {
    let mut draw = Draw::new(u);
    let flaws = Flaws::draw(&mut draw, FLAW_PERCENT);
    Exabeam {
        d: draw,
        depth: Depth::new(2),
        flaws,
        cat: names(),
    }
    .statement()
}

struct Exabeam<'u, 'a> {
    d: Draw<'u, 'a>,
    depth: Depth,
    flaws: Flaws,
    cat: &'static Names,
}

/// Functions a condition or a column calls.
const CALLS: &[&str] = &["RGX", "RGXi", "WLD", "WLDi", "RGX_EXTRACT"];

/// Aggregates a `SELECT` takes.
const AGGREGATES: &[&str] = &["COUNT", "MAX", "MIN", "SUM", "AVG", "DISTINCT_COUNT"];

impl Exabeam<'_, '_> {
    fn statement(&mut self) -> String {
        if self.d.chance(1, 3) {
            let mut out = self.select();
            // An alias after the whole statement.
            if self.d.chance(1, 8) {
                out.push_str(&format!(" AS {}", self.word()));
            }
            return out;
        }
        let mut out = self.expression();
        if self.d.chance(1, 8) {
            // For each value of a field, a statement about it.
            let (field, inner) = (self.field(), self.select());
            let other = self.field();
            out.push_str(&format!(
                " | FOREACH {field} [ {inner} WHERE {other}: @{field} ]"
            ));
        }
        if self.d.chance(1, 6) {
            out.push_str(&format!(" LIMIT {}", 1 + self.d.below(500)));
        }
        out
    }

    fn word(&mut self) -> String {
        self.d.word().to_owned()
    }

    fn field(&mut self) -> String {
        if self.flaws.take(Flaw::UnknownName) {
            return format!("no_such_{}", self.word());
        }
        let at = self.d.below(self.cat.fields.len());
        self.cat
            .fields
            .get(at)
            .cloned()
            .unwrap_or_else(|| "user".to_owned())
    }

    fn select(&mut self) -> String {
        let distinct = if self.d.chance(1, 6) { "DISTINCT " } else { "" };
        let count = length(&mut self.d, 1, 4);
        let columns: Vec<String> = (0..count).map(|_| self.column()).collect();
        let mut out = format!("SELECT {distinct}{}", columns.join(", "));
        if self.d.chance(1, 5) {
            out.push_str(&format!(" FROM {}", self.word()));
        }
        if self.d.chance(4, 5) {
            out.push_str(&format!(" WHERE {}", self.expression()));
        }
        if self.d.chance(2, 5) {
            let by = self.field();
            out.push_str(&format!(" GROUP-BY {by}"));
        }
        if self.d.chance(1, 4) {
            let (by, direction) = (self.field(), *self.d.pick_ref(&["ASC", "DESC"]));
            out.push_str(&format!(" ORDER-BY {by} {direction}"));
        }
        if self.d.chance(1, 4) {
            out.push_str(&format!(" LIMIT {}", 1 + self.d.below(100)));
        }
        out
    }

    fn column(&mut self) -> String {
        let body = match *weighted(&mut self.d, &[(5, 0), (2, 1), (1, 2), (1, 3)]) {
            0 => self.field(),
            1 => {
                let aggregate = *self.d.pick_ref(AGGREGATES);
                if self.flaws.take(Flaw::MissingArgument) {
                    format!("{aggregate}()")
                } else if self.d.flip() {
                    format!("{aggregate}(*)")
                } else {
                    format!("{aggregate}({})", self.field())
                }
            }
            2 => "*".to_owned(),
            _ => {
                let (field, pattern) = (self.field(), self.word());
                format!("RGX_EXTRACT({field}, \"(\\\\w+){pattern}\")")
            }
        };
        if body != "*" && self.d.chance(1, 5) {
            format!("{body} AS {}", self.word())
        } else {
            body
        }
    }

    fn expression(&mut self) -> String {
        let count = *weighted(&mut self.d, &[(3, 1usize), (4, 2), (3, 3), (1, 5)]);
        let mut out = self.negatable();
        for _ in 1..count {
            let connector = *weighted(&mut self.d, &[(6, " AND "), (3, " OR "), (1, " ")]);
            out.push_str(connector);
            out.push_str(&self.negatable());
        }
        out
    }

    fn negatable(&mut self) -> String {
        let term = self.term();
        if self.d.chance(1, 6) {
            format!("NOT {term}")
        } else {
            term
        }
    }

    fn term(&mut self) -> String {
        if self.depth.left() > 0 && self.d.chance(1, 9) {
            let mut inner = String::new();
            if self.depth.enter() {
                inner = self.expression();
                self.depth.leave();
            }
            return format!("({inner})");
        }
        match *weighted(
            &mut self.d,
            &[
                (6, 0),
                (2, 1),
                (2, 2),
                (1, 3),
                (1, 4),
                (1, 5),
                (1, 6),
                (1, 7),
            ],
        ) {
            0 => self.field_term(),
            1 => self.list_term(),
            2 => self.range_term(),
            3 => self.call_term(),
            4 => self.context_term(),
            5 => self.activity(),
            6 => self.free_text(),
            _ => self.window(),
        }
    }

    fn value(&mut self) -> String {
        match *weighted(
            &mut self.d,
            &[
                (5, 0),
                (3, 1),
                (2, 2),
                (1, 3),
                (1, 4),
                (1, 5),
                (1, 6),
                (1, 7),
                (1, 8),
            ],
        ) {
            0 => format!("\"{}\"", self.word()),
            1 => self.word(),
            2 => self.d.below(70_000).to_string(),
            3 => format!(
                "{}.{}.{}.{}",
                self.d.below(256),
                self.d.below(256),
                self.d.below(256),
                self.d.below(256)
            ),
            4 => (*self.d.pick_ref(&["true", "false", "null"])).to_owned(),
            5 => format!("{}*", self.word()),
            6 => "\"\u{e9}\u{1F600}\"".to_owned(),
            7 => format!("\"C:\\\\Users\\\\{}\"", self.word()),
            8 => format!("\"{} \\\"{}\\\"\"", self.word(), self.word()),
            _ => "\"\"".to_owned(),
        }
    }

    fn field_term(&mut self) -> String {
        let field = self.field();
        match *weighted(
            &mut self.d,
            &[
                (6, ":"),
                (2, "=="),
                (2, " != "),
                (1, " > "),
                (1, " >= "),
                (1, " < "),
                (1, ":>="),
            ],
        ) {
            // An ordering takes a number.
            operator if operator.contains(['<', '>']) => {
                format!("{field}{operator}{}", self.d.below(70_000))
            }
            operator => {
                let value = self.value();
                format!("{field}{operator}{value}")
            }
        }
    }

    fn list_term(&mut self) -> String {
        let field = self.field();
        if self.flaws.take(Flaw::EmptyList) {
            return format!("{field}:()");
        }
        let count = length(&mut self.d, 1, 4);
        let items: Vec<String> = (0..count).map(|_| self.value()).collect();
        format!("{field}:({})", items.join(", "))
    }

    fn range_term(&mut self) -> String {
        let field = self.field();
        let (open, close) = *self
            .d
            .pick_ref(&[("[", "]"), ("{", "}"), ("[", "}"), ("{", "]")]);
        let low = self.d.below(1_000);
        let high = if self.d.chance(1, 4) {
            "*".to_owned()
        } else {
            (low + self.d.below(1_000)).to_string()
        };
        format!("{field}:{open}{low} TO {high}{close}")
    }

    /// A rule's time window: from a day to now, or between two days.
    fn window(&mut self) -> String {
        let day = |d: &mut Draw<'_, '_>| {
            format!(
                "2026-{:02}-{:02}T00:00:00Z",
                1 + d.below(12),
                1 + d.below(28)
            )
        };
        let from = day(&mut self.d);
        let to = if self.d.flip() {
            "*".to_owned()
        } else {
            day(&mut self.d)
        };
        format!("time:[{from} TO {to}]")
    }

    fn call_term(&mut self) -> String {
        let field = self.field();
        let call = *self.d.pick_ref(&CALLS[..4]);
        if self.flaws.take(Flaw::MissingArgument) {
            return format!("{field}:{call}()");
        }
        let word = self.word();
        format!("{field}:{call}(\"{word}\")")
    }

    fn context_term(&mut self) -> String {
        let field = self.field();
        let table = self.word();
        if self.d.flip() {
            format!("{field} IN \"{table}\"")
        } else {
            let column = self.word();
            format!("{field} IN \"{table}\".\"{column}\"")
        }
    }

    fn activity(&mut self) -> String {
        if self.d.flip() && !self.cat.outcomes.is_empty() {
            let at = self.d.below(self.cat.outcomes.len());
            let outcome = self.cat.outcomes.get(at).cloned().unwrap_or_default();
            return format!("outcome:\"{outcome}\"");
        }
        let at = self.d.below(self.cat.activities.len().max(1));
        let activity = self
            .cat
            .activities
            .get(at)
            .cloned()
            .unwrap_or_else(|| "process-create".to_owned());
        format!("activity_type:\"{activity}\"")
    }

    fn free_text(&mut self) -> String {
        match self.d.below(3) {
            0 => format!("\"{} {}\"", self.word(), self.word()),
            1 => self.word(),
            _ => format!("{}*", self.word()),
        }
    }
}
