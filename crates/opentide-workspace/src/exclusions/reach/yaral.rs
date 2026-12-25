//! What a Google SecOps rule takes: an entry on an event variable whose
//! `condition` does not negate it or a group, bounds every count only from
//! below, and reads an outcome of a rule with a `match` section only so, where
//! it is one `count`, `count_distinct` or `max`.
//!
//! The condition is read by a grammar of its own that holds only the forms
//! that are taken: whatever it cannot read is refused.
//!
//! Verus: out of scope (rule 3): a finite table of condition forms, each held by the spec's forms.yaml

use std::collections::{BTreeMap, BTreeSet};

use opentide_core::json::Json;
use opentide_schema::objects::platform::Exclusion;
use opentide_yaral::{SyntaxKind as S, lexer};

use super::super::yaral::event_variables;
use super::{Reach, Row, Unsafe, quoted};

/// The deepest parentheses of a condition that is read.
const DEEPEST: usize = 64;

/// What a Google SecOps block's entries are held to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Rule {
    condition: String,
    /// The event variables of `events`.
    events: BTreeSet<String>,
    /// Each outcome variable and the function it is one call of, when it is.
    outcomes: BTreeMap<String, Option<String>>,
    /// Whether the rule has a `match` section.
    windowed: bool,
}

pub(super) fn rule(block: &Json) -> Reach {
    let text = |key: &str| block.get(key).and_then(Json::as_str);
    let Some(condition) = text("condition") else {
        return Reach::unjudged(
            &["condition"],
            "",
            "the rule has no `condition` to read".to_owned(),
        );
    };
    Reach::Yaral(Box::new(Rule {
        condition: condition.to_owned(),
        events: event_variables(text("events").unwrap_or_default())
            .into_iter()
            .map(str::to_owned)
            .collect(),
        outcomes: outcomes(text("outcome").unwrap_or_default()),
        windowed: block
            .get("match")
            .is_some_and(|section| !matches!(section, Json::Null)),
    }))
}

#[derive(Debug, Clone, Copy)]
struct Token<'s> {
    kind: S,
    text: &'s str,
    start: usize,
}

/// The lexemes of `source` that are no blank and no comment.
fn tokens(source: &str) -> Vec<Token<'_>> {
    lexer::lex(source)
        .into_iter()
        .filter_map(|lexeme| {
            let start = usize::from(lexeme.range.start());
            let text = source.get(start..usize::from(lexeme.range.end()))?;
            Some(Token {
                kind: S::from_raw(lexeme.kind),
                text,
                start,
            })
        })
        .filter(|token| !matches!(token.kind, S::WHITESPACE | S::COMMENT))
        .collect()
}

/// Each `$name =` of `outcome`, and the function its value is one call of.
fn outcomes(outcome: &str) -> BTreeMap<String, Option<String>> {
    let tokens = tokens(outcome);
    let mut depth = 0_usize;
    let mut starts = Vec::new();
    for (at, token) in tokens.iter().enumerate() {
        match token.kind {
            S::L_PAREN | S::L_BRACK | S::INDEX_L_BRACK => depth += 1,
            S::R_PAREN | S::R_BRACK => depth = depth.saturating_sub(1),
            S::VAR_TOKEN if depth == 0 && tokens.get(at + 1).is_some_and(|t| t.kind == S::EQ) => {
                starts.push(at);
            }
            _ => {}
        }
    }
    let ends = starts
        .iter()
        .skip(1)
        .copied()
        .chain(std::iter::once(tokens.len()));
    let mut found = BTreeMap::new();
    for (&start, end) in starts.iter().zip(ends) {
        let name = tokens.get(start).map_or("", |token| token.text).to_owned();
        let value = tokens.get(start + 2..end).unwrap_or_default();
        let call = call(value);
        // A name written twice is not one call.
        found
            .entry(name)
            .and_modify(|function| *function = None)
            .or_insert(call);
    }
    found
}

/// The function `value` is one call of, whole.
fn call(value: &[Token<'_>]) -> Option<String> {
    let [name, open, rest @ ..] = value else {
        return None;
    };
    if open.kind != S::L_PAREN {
        return None;
    }
    let mut depth = 1_usize;
    for (at, token) in rest.iter().enumerate() {
        match token.kind {
            S::L_PAREN => depth += 1,
            S::R_PAREN => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            return (at + 1 == rest.len()).then(|| name.text.to_ascii_lowercase());
        }
    }
    None
}

impl Rule {
    /// Why `entry` could add alerts, or `None`.
    pub(super) fn judge(&self, entry: &Exclusion) -> Option<Unsafe> {
        let mut named = BTreeSet::new();
        for condition in entry.r#match.iter().flatten() {
            named.extend(event_variables(&condition.field));
        }
        if let Some(raw) = &entry.raw {
            named.extend(event_variables(raw));
        }
        // The one event variable the entry reads, when it reads one.
        let variable = match (named.len(), named.first()) {
            (1, Some(one)) => Some((*one).to_owned()),
            _ => None,
        };
        let tokens = tokens(&self.condition);
        let refused = self.read(variable.as_deref(), &tokens);
        let mut why = refused.err()?;
        if why.row == Row::MissingEvent {
            why.offers = self.takes(variable.as_deref(), &tokens);
        }
        Some(why)
    }

    /// The event variables an entry is taken on: `None` for every one of
    /// `events`, else those that are, with why another is not; why, when no
    /// entry is taken.
    pub(super) fn takes_on(&self) -> Result<Option<(Vec<String>, Unsafe)>, Unsafe> {
        let tokens = tokens(&self.condition);
        let mut taken = Vec::new();
        let mut refused = None;
        for event in &self.events {
            match self.read(Some(event), &tokens) {
                Ok(()) => taken.push(event.clone()),
                Err(why) => {
                    refused.get_or_insert(why);
                }
            }
        }
        match refused {
            Some(why) if taken.is_empty() => Err(why),
            Some(why) => Ok(Some((taken, why))),
            // No event variable to tell apart: the condition alone decides.
            None if self.events.is_empty() => self.read(None, &tokens).map(|()| None),
            None => Ok(None),
        }
    }

    /// The event variables, other than `not`, that the condition reads and an
    /// entry on would be taken on: what an entry could be on instead.
    fn takes(&self, not: Option<&str>, tokens: &[Token<'_>]) -> Vec<String> {
        let read: BTreeSet<&str> = tokens
            .iter()
            .filter(|token| matches!(token.kind, S::VAR_TOKEN | S::COUNT_TOKEN))
            .filter_map(|token| token.text.get(1..))
            .collect();
        self.events
            .iter()
            .filter(|event| Some(event.as_str()) != not)
            .filter(|event| event.get(1..).is_some_and(|name| read.contains(name)))
            .filter(|event| self.read(Some(event), tokens).is_ok())
            .cloned()
            .collect()
    }

    /// The condition as an entry on the event variable `entry` reads it.
    fn read(&self, entry: Option<&str>, tokens: &[Token<'_>]) -> Result<(), Unsafe> {
        let mut reader = Reader {
            rule: self,
            entry,
            tokens,
            at: 0,
            depth: 0,
        };
        reader.or()?;
        if reader.at == tokens.len() {
            Ok(())
        } else {
            Err(reader.unreadable())
        }
    }
}

/// A comparison's direction, from the value's side.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Bound {
    Below,
    Other,
}

struct Reader<'r, 's> {
    rule: &'r Rule,
    entry: Option<&'r str>,
    tokens: &'r [Token<'s>],
    at: usize,
    depth: usize,
}

impl<'s> Reader<'_, 's> {
    fn peek(&self) -> Option<Token<'s>> {
        self.tokens.get(self.at).copied()
    }

    fn take(&mut self) -> Option<Token<'s>> {
        let token = self.peek()?;
        self.at += 1;
        Some(token)
    }

    fn eat(&mut self, kind: S) -> bool {
        let found = self.peek().is_some_and(|token| token.kind == kind);
        if found {
            self.at += 1;
        }
        found
    }

    /// The condition's text from the token at `from` to the one before the
    /// cursor.
    fn since(&self, from: usize) -> &str {
        let start = self.tokens.get(from).map_or(0, |token| token.start);
        let end = self
            .at
            .checked_sub(1)
            .and_then(|last| self.tokens.get(last))
            .map_or(start, |token| token.start + token.text.len());
        self.rule.condition.get(start..end).unwrap_or_default()
    }

    /// A refusal that quotes the condition from the token at `from` to the
    /// one before the cursor.
    fn refused(&self, row: Row, from: usize, has: String) -> Unsafe {
        let start = self.tokens.get(from).map_or(0, |token| token.start);
        Unsafe::new(row, &["condition"], self.since(from), has)
            .starting(&self.rule.condition, start)
    }

    fn unreadable(&self) -> Unsafe {
        Unsafe::new(
            Row::Unjudged,
            &["condition"],
            "",
            format!("the rule has `condition: {}`", quoted(&self.rule.condition)),
        )
    }

    fn or(&mut self) -> Result<(), Unsafe> {
        self.and()?;
        while self.eat(S::OR_KW) {
            self.and()?;
        }
        Ok(())
    }

    fn and(&mut self) -> Result<(), Unsafe> {
        self.unary()?;
        while self.eat(S::AND_KW) {
            self.unary()?;
        }
        Ok(())
    }

    fn unary(&mut self) -> Result<(), Unsafe> {
        let from = self.at;
        let Some(token) = self.peek() else {
            return Err(self.unreadable());
        };
        match token.kind {
            S::NOT_KW | S::BANG => self.negation(),
            S::L_PAREN => {
                self.at += 1;
                self.depth += 1;
                if self.depth > DEEPEST {
                    return Err(self.unreadable());
                }
                self.or()?;
                self.depth -= 1;
                if self.eat(S::R_PAREN) {
                    Ok(())
                } else {
                    Err(self.unreadable())
                }
            }
            _ => {
                let left = self.operand().ok_or_else(|| self.unreadable())?;
                let Some(operator) = self.operator() else {
                    return self.bare(left, from);
                };
                let right = self.operand().ok_or_else(|| self.unreadable())?;
                self.comparison(left, operator, right, from)
            }
        }
    }

    /// `not $e`, taken only on another event variable than the entry's.
    fn negation(&mut self) -> Result<(), Unsafe> {
        let from = self.at;
        self.at += 1;
        let Some(next) = self.take() else {
            return Err(self.unreadable());
        };
        let other = next.kind == S::VAR_TOKEN
            && self.rule.events.contains(next.text)
            && self.entry.is_some_and(|entry| entry != next.text);
        if other {
            return Ok(());
        }
        let row = if next.kind == S::VAR_TOKEN && self.entry == Some(next.text) {
            Row::MissingEvent
        } else {
            Row::Unjudged
        };
        let mut depth = usize::from(next.kind == S::L_PAREN);
        while depth > 0 {
            match self.take().map(|token| token.kind) {
                Some(S::L_PAREN) => depth += 1,
                Some(S::R_PAREN) => depth -= 1,
                Some(_) => {}
                None => break,
            }
        }
        let text = self.since(from);
        let has = format!("the rule's condition has `{}`", quoted(text));
        Err(self.refused(row, from, has))
    }

    /// `$e`, `#e` or a number.
    fn operand(&mut self) -> Option<Token<'s>> {
        let token = self.take()?;
        match token.kind {
            S::VAR_TOKEN | S::COUNT_TOKEN | S::INTEGER | S::FLOAT => Some(token),
            S::MINUS => self
                .take()
                .filter(|number| matches!(number.kind, S::INTEGER | S::FLOAT)),
            _ => None,
        }
    }

    fn operator(&mut self) -> Option<S> {
        let kind = self.peek()?.kind;
        matches!(
            kind,
            S::EQ | S::NOT_EQ | S::LT | S::LT_EQ | S::GT | S::GT_EQ
        )
        .then(|| {
            self.at += 1;
            kind
        })
    }

    /// A variable on its own: the event, or the value, exists.
    fn bare(&mut self, token: Token<'s>, from: usize) -> Result<(), Unsafe> {
        if token.kind != S::VAR_TOKEN {
            return Err(self.unreadable());
        }
        if self.rule.windowed && self.rule.outcomes.contains_key(token.text) {
            let text = self.since(from);
            let has = format!(
                "the rule's condition reads the outcome `{}` on its own",
                quoted(text)
            );
            return Err(self.refused(Row::Unjudged, from, has));
        }
        Ok(())
    }

    fn comparison(
        &mut self,
        left: Token<'s>,
        operator: S,
        right: Token<'s>,
        from: usize,
    ) -> Result<(), Unsafe> {
        let number = |token: Token<'_>| matches!(token.kind, S::INTEGER | S::FLOAT);
        let (value, bound) = match (number(left), number(right)) {
            (false, true) => (
                left,
                match operator {
                    S::GT | S::GT_EQ => Bound::Below,
                    _ => Bound::Other,
                },
            ),
            (true, false) => (
                right,
                match operator {
                    S::LT | S::LT_EQ => Bound::Below,
                    _ => Bound::Other,
                },
            ),
            _ => {
                let text = self.since(from);
                let has = format!(
                    "the rule's condition compares `{}`, not one value with a number",
                    quoted(text)
                );
                return Err(self.refused(Row::TooFew, from, has));
            }
        };
        let text = self.since(from);
        if value.kind == S::VAR_TOKEN {
            // Without a `match` section an outcome is of one event.
            if !self.rule.windowed {
                return Ok(());
            }
            let function = self.rule.outcomes.get(value.text);
            let name = value.text;
            let row = match function.and_then(Option::as_deref) {
                Some("count" | "count_distinct" | "max") if bound == Bound::Below => return Ok(()),
                Some("count" | "count_distinct" | "max") => Row::MissingEvent,
                Some("sum" | "avg" | "min" | "stddev") => Row::Statistic,
                _ => Row::Unjudged,
            };
            let has = match function.and_then(Option::as_deref) {
                Some(function) => format!(
                    "the rule's condition has `{}`, and `{name}` is a `{function}` over the \
                     events",
                    quoted(text)
                ),
                None => format!(
                    "the rule's condition has `{}`, and `{name}` is not one `count`, \
                     `count_distinct` or `max`",
                    quoted(text)
                ),
            };
            return Err(self.refused(row, from, has));
        }
        if bound == Bound::Below {
            return Ok(());
        }
        let has = format!(
            "the rule's condition has `{}`, a count that is not bounded only from below",
            quoted(text)
        );
        Err(self.refused(Row::MissingEvent, from, has))
    }
}
