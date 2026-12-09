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
use crate::choose;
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
        let body = choose!(self.d;
            5 => self.field(),
            2 => self.aggregate_column(),
            1 => "*".to_owned(),
            else 1 => self.extract_column(),
        );
        if body != "*" && self.d.chance(1, 5) {
            format!("{body} AS {}", self.word())
        } else {
            body
        }
    }

    /// An aggregate over `*`, a field, or nothing (the flaw).
    fn aggregate_column(&mut self) -> String {
        let aggregate = *self.d.pick_ref(AGGREGATES);
        if self.flaws.take(Flaw::MissingArgument) {
            format!("{aggregate}()")
        } else if self.d.flip() {
            format!("{aggregate}(*)")
        } else {
            format!("{aggregate}({})", self.field())
        }
    }

    /// `RGX_EXTRACT(field, "(\\w+)pattern")`.
    fn extract_column(&mut self) -> String {
        let (field, pattern) = (self.field(), self.word());
        format!("RGX_EXTRACT({field}, \"(\\\\w+){pattern}\")")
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
        choose!(self.d;
            6 => self.field_term(),
            2 => self.list_term(),
            2 => self.range_term(),
            1 => self.call_term(),
            1 => self.context_term(),
            1 => self.activity(),
            1 => self.free_text(),
            else 1 => self.window(),
        )
    }

    fn value(&mut self) -> String {
        choose!(self.d;
            5 => format!("\"{}\"", self.word()),
            3 => self.word(),
            2 => self.d.below(70_000).to_string(),
            1 => format!(
                "{}.{}.{}.{}",
                self.d.below(256),
                self.d.below(256),
                self.d.below(256),
                self.d.below(256)
            ),
            1 => (*self.d.pick_ref(&["true", "false", "null"])).to_owned(),
            1 => format!("{}*", self.word()),
            1 => "\"\u{e9}\u{1F600}\"".to_owned(),
            1 => format!("\"C:\\\\Users\\\\{}\"", self.word()),
            else 1 => format!("\"{} \\\"{}\\\"\"", self.word(), self.word()),
        )
    }

    fn field_term(&mut self) -> String {
        let field = self.field();
        choose!(self.d;
            6 => self.comparison(&field, ":"),
            2 => self.comparison(&field, "=="),
            2 => self.comparison(&field, " != "),
            1 => self.ordering(&field, " > "),
            1 => self.ordering(&field, " >= "),
            1 => self.ordering(&field, " < "),
            else 1 => self.ordering(&field, ":>="),
        )
    }

    /// `field<operator>value`.
    fn comparison(&mut self, field: &str, operator: &str) -> String {
        let value = self.value();
        format!("{field}{operator}{value}")
    }

    /// `field<operator>number`: an ordering takes a number.
    fn ordering(&mut self, field: &str, operator: &str) -> String {
        format!("{field}{operator}{}", self.d.below(70_000))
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
        choose!(self.d;
            1 => format!("\"{} {}\"", self.word(), self.word()),
            1 => self.word(),
            else 1 => format!("{}*", self.word()),
        )
    }
}

#[cfg(test)]
mod tests {
    use arbitrary::Unstructured;

    use crate::generate::query::tests::buffers;

    /// Every alternative of every `choose!` of this file is written
    /// (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("exabeam.rs"),
            0x96df_82b1_2ac3_3d90,
            |written| {
                for bytes in buffers(1_500, 0x3164_0000_0004) {
                    written.add(&super::query(&mut Unstructured::new(&bytes)));
                }
            },
        );
    }

    use super::{Depth, Exabeam, Flaws, names};
    use crate::generate::Draw;

    /// What `f` writes over a range of draws, with no flaw.
    fn draws(f: impl Fn(&mut Exabeam<'_, '_>) -> String) -> Vec<String> {
        buffers(400, 0x3164_0000_0007)
            .iter()
            .map(|bytes| {
                let mut u = Unstructured::new(bytes);
                let mut d = Draw::new(&mut u);
                let flaws = Flaws::draw(&mut d, 0);
                f(&mut Exabeam {
                    d,
                    depth: Depth::new(2),
                    flaws,
                    cat: names(),
                })
            })
            .collect()
    }

    #[test]
    fn an_extracting_column_calls_rgx_extract_on_a_field_with_a_pattern() {
        for text in draws(|e| e.extract_column()) {
            assert!(text.starts_with("RGX_EXTRACT("), "{text}");
            assert!(
                text.contains(", \"(\\\\w+)") && text.ends_with("\")"),
                "{text}"
            );
        }
    }

    #[test]
    fn an_ordering_term_ends_in_a_number_and_the_others_do_not_name_one() {
        let texts = draws(|e| e.field_term());
        let ordering: Vec<&String> = texts
            .iter()
            .filter(|t| t.contains(['<', '>']) && !t.contains('"'))
            .collect();
        assert!(ordering.len() > 10, "{}", ordering.len());
        for text in ordering {
            assert!(text.ends_with(|c: char| c.is_ascii_digit()), "{text}");
        }
        for operator in [":", "==", " != ", " > ", " >= ", " < ", ":>="] {
            assert!(texts.iter().any(|t| t.contains(operator)), "{operator}");
        }
        assert!(texts.iter().all(|t| t.len() > 3));
    }

    #[test]
    fn a_free_text_term_is_a_phrase_a_word_or_a_prefix() {
        let texts = draws(|e| e.free_text());
        let has = |f: &dyn Fn(&str) -> bool| texts.iter().any(|t| f(t));
        assert!(
            has(&|t| t.starts_with('"') && t.ends_with('"') && t.contains(' ')),
            "phrase"
        );
        assert!(has(&|t| t.chars().all(|c| c.is_ascii_alphabetic())), "word");
        assert!(has(&|t| t.ends_with('*')), "prefix");
        assert!(texts.iter().all(|t| !t.is_empty() && t != "xyzzy"));
    }
}
