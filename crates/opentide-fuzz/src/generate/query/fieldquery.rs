//! What the field-query generators share (#2771): the values a field of a kind
//! takes, the boolean structure around terms, and the slip that makes a query
//! slightly wrong (a dangling operator, an unclosed parenthesis or quote, a
//! field with no value).
//!
//! Each language writes its own terms (its ranges, wildcards and phrases are
//! its own); the structure of `and`, `or`, `not` and parentheses is the same
//! shape in all four, with different spellings.

use super::combine::{Depth, weighted};
use super::fieldcat::{Field, Kind};
use crate::choose;
use crate::generate::Draw;

/// How many queries in a hundred have a slip.
pub const SLIP_PERCENT: u8 = 8;

/// What can be slightly wrong with a field query.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Slip {
    /// The query ends in an operator (`a and`).
    DanglingOperator,
    /// A parenthesis is not closed.
    UnclosedParen,
    /// A quoted value is not closed.
    UnclosedQuote,
    /// A field has no value (`field:`).
    NoValue,
}

/// The slip a query has, at most one: drawn before the query, applied at the
/// first place that fits it ([`Slips::take`]).
#[derive(Debug, Clone, Copy)]
pub struct Slips {
    pending: Option<Slip>,
}

impl Slips {
    /// Draws whether the query has a slip, and which.
    pub fn draw(draw: &mut Draw<'_, '_>) -> Self {
        if !draw.chance(SLIP_PERCENT, 100) {
            return Self { pending: None };
        }
        let slip = *draw.pick_ref(&[
            Slip::DanglingOperator,
            Slip::UnclosedParen,
            Slip::UnclosedQuote,
            Slip::NoValue,
        ]);
        Self {
            pending: Some(slip),
        }
    }

    /// Whether a slip is still to be applied: before the query is written, whether
    /// it was drawn one.
    #[must_use]
    pub fn pending(&self) -> bool {
        self.pending.is_some()
    }

    /// Whether the query's slip is `kind`: true once, and it is spent.
    pub fn take(&mut self, kind: Slip) -> bool {
        if self.pending == Some(kind) {
            self.pending = None;
            true
        } else {
            false
        }
    }
}

/// How a language spells the boolean structure.
pub struct Spelling {
    /// What joins two clauses, each with its weight (a space is an implicit
    /// operator in Lucene and Datadog).
    pub joins: &'static [(u32, &'static str)],
    /// What negates a clause: written before it.
    pub nots: &'static [&'static str],
}

/// Everything a generator carries.
pub struct Cx<'u, 'a> {
    /// The bytes.
    pub d: Draw<'u, 'a>,
    /// The nesting left.
    pub depth: Depth,
    /// The query's slip.
    pub slips: Slips,
    /// What a language lets a backslash escape in a value, written out
    /// (`\-`, `\ `): an awkward value uses one.
    pub escapes: &'static [&'static str],
}

impl<'u, 'a> Cx<'u, 'a> {
    /// A context over `draw`, with a slip drawn.
    pub fn new(mut draw: Draw<'u, 'a>, depth: u8) -> Self {
        let slips = Slips::draw(&mut draw);
        Self {
            d: draw,
            depth: Depth::new(depth),
            slips,
            escapes: &["\\-", "\\ "],
        }
    }

    /// One of `fields` (a plain word when there is none).
    pub fn field<'f>(&mut self, fields: &'f [Field]) -> Option<&'f Field> {
        if fields.is_empty() {
            return None;
        }
        Some(self.d.pick_ref(fields))
    }

    /// A word.
    pub fn word(&mut self) -> &'static str {
        self.d.word()
    }

    /// A value of `kind`, unquoted and with no special character.
    pub fn plain_value(&mut self, kind: Kind) -> String {
        match kind {
            Kind::Number => self.number(),
            Kind::Boolean => (*self.d.pick_ref(&["true", "false"])).to_owned(),
            Kind::Date => self.d.date(),
            Kind::Ip => self.ip(),
            Kind::Text => self.text_value(),
        }
    }

    /// A word, now and then an awkward one: with a non-ASCII letter or a
    /// character a language escapes.
    fn text_value(&mut self) -> String {
        let word = self.word();
        if !self.d.chance(1, 10) {
            return word.to_owned();
        }
        choose!(self.d;
            1 => "caf\u{e9}".to_owned(),
            1 => self.escaped(word),
            else 1 => "\u{1F600}x".to_owned(),
        )
    }

    /// `word` twice, with one of the language's escapes between.
    fn escaped(&mut self, word: &str) -> String {
        let escape = *self.d.pick_ref(self.escapes);
        format!("{word}{escape}{word}")
    }

    /// A number, whole most of the time.
    pub fn number(&mut self) -> String {
        if self.d.chance(1, 8) {
            format!("{}.{}", self.d.below(100), self.d.below(100))
        } else {
            self.d.below(70_000).to_string()
        }
    }

    /// An IPv4 address.
    pub fn ip(&mut self) -> String {
        let octet = |d: &mut Draw<'_, '_>| d.below(256);
        format!(
            "{}.{}.{}.{}",
            octet(&mut self.d),
            octet(&mut self.d),
            octet(&mut self.d),
            octet(&mut self.d)
        )
    }

    /// A word with a wildcard at its end or middle (`pow*`, `p?wer`).
    pub fn wildcard(&mut self) -> String {
        let word = self.word();
        let at = self.d.below(word.len().max(1)).max(1).min(word.len());
        let (head, tail) = word.split_at(at);
        choose!(self.d;
            1 => format!("{head}*"),
            1 => format!("{head}*{tail}"),
            else 1 => format!("{head}?{tail}"),
        )
    }

    /// `text` quoted with `"`; its closing quote is the one a slip drops.
    pub fn quoted(&mut self, text: &str) -> String {
        if self.slips.take(Slip::UnclosedQuote) {
            format!("\"{text}")
        } else {
            format!("\"{text}\"")
        }
    }

    /// A phrase of one to three words, quoted; now and then an awkward one: empty,
    /// with a quote inside it, or with non-ASCII letters.
    pub fn phrase(&mut self) -> String {
        let text = if self.d.chance(1, 10) {
            choose!(self.d;
                1 => String::new(),
                1 => format!("{} \\\"{}\\\" {}", self.word(), self.word(), self.word()),
                else 1 => "caf\u{e9} \u{1F600}".to_owned(),
            )
        } else {
            self.d.name()
        };
        self.quoted(&text)
    }

    /// A boolean expression of terms: clauses joined by the language's joins,
    /// some negated, some parenthesised sub-expressions. `term` writes a term.
    pub fn expression(
        &mut self,
        spelling: &Spelling,
        term: &mut dyn FnMut(&mut Self) -> String,
    ) -> String {
        let clauses = 1 + *weighted(&mut self.d, &[(5, 0usize), (4, 1), (2, 2), (1, 3)]);
        let mut out = String::new();
        for index in 0..clauses {
            if index > 0 {
                out.push_str(weighted(&mut self.d, spelling.joins));
            }
            if self.d.chance(1, 5) {
                out.push_str(self.d.pick_ref(spelling.nots));
            }
            let grouped = self.depth.enter();
            if grouped && self.d.chance(1, 3) {
                let inner = self.expression(spelling, term);
                out.push('(');
                out.push_str(&inner);
                if !self.slips.take(Slip::UnclosedParen) {
                    out.push(')');
                }
            } else {
                out.push_str(&term(self));
            }
            if grouped {
                self.depth.leave();
            }
        }
        if self.slips.take(Slip::DanglingOperator) {
            out.push_str(weighted(&mut self.d, spelling.joins));
        }
        out
    }
}

#[cfg(test)]
mod ip_tests {
    use super::*;
    use arbitrary::Unstructured;

    #[test]
    fn ip_is_four_octets_and_they_vary() {
        let mut seen = std::collections::HashSet::new();
        for seed in 0..50u32 {
            let bytes: Vec<u8> = (0..64u32)
                .flat_map(|i| seed.wrapping_mul(40_503).wrapping_add(i * 31).to_le_bytes())
                .collect();
            let mut u = Unstructured::new(&bytes);
            let mut cx = Cx::new(Draw::new(&mut u), 3);
            let ip = cx.ip();
            let parts: Vec<&str> = ip.split('.').collect();
            assert_eq!(parts.len(), 4, "{ip}");
            assert!(parts.iter().all(|p| p.parse::<u8>().is_ok()), "{ip}");
            seen.insert(ip);
        }
        assert!(seen.len() > 10);
    }

    /// A value with an escape holds two copies of the word, the language's
    /// escape between them.
    #[test]
    fn an_escaped_value_has_its_escape_between_two_copies_of_the_word() {
        let mut u = Unstructured::new(&[0; 8]);
        let mut cx = Cx::new(Draw::new(&mut u), 3);
        cx.escapes = &["\\:"];
        assert_eq!(cx.escaped("ab"), "ab\\:ab");
    }

    /// A wildcard is a word's head, a `*` or a `?`, and maybe its tail.
    #[test]
    fn a_wildcard_is_made_of_letters_and_one_star_or_question_mark() {
        for bytes in super::super::tests::buffers(300, 0x2771_0000_0005) {
            let mut u = Unstructured::new(&bytes);
            let mut cx = Cx::new(Draw::new(&mut u), 3);
            let text = cx.wildcard();
            let marks = text.chars().filter(|c| matches!(c, '*' | '?')).count();
            assert_eq!(marks, 1, "{text}");
            assert!(
                text.chars()
                    .all(|c| c.is_ascii_lowercase() || matches!(c, '*' | '?')),
                "{text}"
            );
            assert!(!text.starts_with(['*', '?']), "{text}");
        }
    }

    /// Every alternative of every `choose!` of this file is written, through
    /// the three languages that share it (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("fieldquery.rs"),
            0x3890_442f_2db9_70ea,
            |written| {
                for bytes in super::super::tests::buffers(3_000, 0x2771_0000_0001) {
                    written.add(&super::super::kuery::query(&mut Unstructured::new(&bytes)));
                    written.add(&super::super::lucene::query(
                        &mut Unstructured::new(&bytes),
                        "",
                    ));
                    written.add(&super::super::datadog::query(&mut Unstructured::new(
                        &bytes,
                    )));
                }
            },
        );
    }
}
