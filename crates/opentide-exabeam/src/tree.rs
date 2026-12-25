//! What the grammar ([`crate::parser`]) records of a query as it reads it:
//! the events and the lexemes [`opentide_parse::build`] makes the tree of. It
//! never decides what the grammar reads, so the proof of the grammar takes it
//! as opaque and claims nothing of it.
//!
//! Verus: out of scope (rule 5): it records what the grammar read; the lexemes' tiling is proved in `tiling`, and no answer goes back to the grammar

use crate::lexer::{lex, tail};
use crate::parser::{GRAMMAR, ParseError};
use crate::syntax::SyntaxKind as K;
use crate::tiling::{Recorded, Tiling};
use opentide_parse::{ErrorKind, Event, Parse, TokenSet, build};
use vstd::prelude::*;

/// The kind of a punctuation character's token.
#[verus_verify(external_body)]
pub(crate) fn punctuation(ch: char) -> K {
    match ch {
        '(' => K::LParen,
        ')' => K::RParen,
        '[' => K::LBracket,
        ']' => K::RBracket,
        '{' => K::LBrace,
        '}' => K::RBrace,
        ',' => K::Comma,
        '|' => K::Pipe,
        '.' => K::Dot,
        '*' => K::Star,
        ':' => K::Colon,
        '=' => K::Eq,
        '<' => K::Lt,
        '>' => K::Gt,
        _ => K::Other,
    }
}

/// The events and the lexemes of a parse.
#[verus_verify(external_body)]
pub(crate) struct Tree<'a> {
    text: &'a str,
    events: Vec<Event>,
    /// The lexemes recorded, and how far they cover the text: a tiling
    /// (`crate::tiling`, proved).
    tiles: Tiling<'a>,
    /// Each open node's start event, and its kind; `None` for a node that
    /// is one only if it gets a second operand (an `OR` or `AND` chain).
    open: Vec<(usize, Option<K>)>,
}

#[verus_verify]
impl<'a> Tree<'a> {
    #[verus_verify(external_body)]
    pub(crate) fn new(text: &'a str) -> Self {
        Tree {
            text,
            events: Vec::new(),
            tiles: Tiling::new(text, K::Whitespace.raw(), K::Error.raw()),
            open: Vec::new(),
        }
    }

    /// Opens a node of `kind`.
    #[verus_verify(external_body)]
    pub(crate) fn start(&mut self, kind: K) {
        self.open(Some(kind));
    }

    /// Opens a node that is one only if it is committed: an `OR` or `AND`
    /// chain.
    #[verus_verify(external_body)]
    pub(crate) fn chain(&mut self) {
        self.open(None);
    }

    #[verus_verify(external_body)]
    fn open(&mut self, kind: Option<K>) {
        self.open.push((self.events.len(), kind));
        self.events.push(Event::Start {
            kind: kind.unwrap_or(K::Error).raw(),
            forward_parent: None,
        });
    }

    /// Closes the innermost open node as `kind`.
    #[verus_verify(external_body)]
    pub(crate) fn complete(&mut self, kind: K) {
        if let Some((at, _)) = self.open.pop() {
            if let Some(Event::Start { kind: k, .. }) = self.events.get_mut(at) {
                *k = kind.raw();
            }
            self.events.push(Event::Finish);
        }
    }

    /// Makes the innermost open node one of `kind`: an `AND` or `OR` chain
    /// once it has its second operand, so an error inside it is inside it.
    #[verus_verify(external_body)]
    pub(crate) fn commit(&mut self, kind: K) {
        if let Some(last) = self.open.last_mut() {
            last.1 = Some(kind);
        }
    }

    /// Drops the innermost open node: its tokens go to its parent.
    #[verus_verify(external_body)]
    pub(crate) fn abandon(&mut self) {
        if let Some((at, _)) = self.open.pop()
            && let Some(event) = self.events.get_mut(at)
        {
            *event = Event::Tombstone;
        }
    }

    /// A token of `kind` over `start..end`, after the blanks before it. One
    /// that starts before the end of the last is an error token from there,
    /// and one inside what is already read is none (`Tiling::token`): the
    /// lexemes never overlap. `Tiling::token` records the blanks itself
    /// unless it records nothing, so they are recorded here only then: one
    /// call per token on the common path (#3225's throughput).
    #[verus_verify(external_body)]
    pub(crate) fn token(&mut self, kind: K, start: usize, end: usize) {
        // Only blanks lie between the covered end and `start` (debug builds); a
        // `start` before the covered end reads as no gap.
        debug_assert!(
            self.text
                .get(self.tiles.covered()..start)
                .is_none_or(|gap| gap.chars().all(char::is_whitespace)),
            "only blanks between tokens: {:?}",
            self.text.get(self.tiles.covered()..start)
        );
        let recorded = match self.tiles.token(kind.raw(), start, end) {
            Recorded::Token => kind,
            Recorded::Error => K::Error,
            Recorded::Nothing => {
                self.tiles.gap(start);
                return;
            }
        };
        self.events.push(Event::Token {
            kind: recorded.raw(),
        });
    }

    /// The text from the last token on, in an error node, cut into the
    /// context-free lexer's pieces.
    #[verus_verify(external_body)]
    pub(crate) fn unread(&mut self) {
        self.start(K::Error);
        let from = self.tiles.covered();
        for piece in lex(tail(self.text, from)) {
            let kind = K::from_raw(piece.kind);
            let (start, end) = (
                from + usize::from(piece.range.start()),
                from + usize::from(piece.range.end()),
            );
            if kind == K::Whitespace {
                // The lexer's blanks, a byte-order mark first among them.
                self.tiles.gap(end);
            } else {
                self.token(kind, start, end);
            }
        }
        self.complete(K::Error);
    }

    /// The text of `start..end` an aggregation passes over, a token a word.
    #[verus_verify(external_body)]
    pub(crate) fn skipped(&mut self, start: usize, end: usize) {
        let mut at = start;
        for word in crate::lexer::span(self.text, start, end).split(char::is_whitespace) {
            if !word.is_empty() {
                self.token(K::Skipped, at, at + word.len());
            }
            at += word.len();
            at += tail(self.text, at).chars().next().map_or(0, char::len_utf8);
        }
    }

    /// The parse: after an `error`, the rest of the text is in an error node.
    #[verus_verify(external_body)]
    pub(crate) fn finish(mut self, error: Option<&ParseError>) -> Parse {
        if let Some(err) = error {
            self.events.push(Event::Error {
                kind: ErrorKind::Syntax,
                message: err.message.clone(),
                expected: TokenSet::EMPTY,
                says_expected: false,
            });
            self.unread();
        }
        while let Some(&(_, kind)) = self.open.last() {
            match kind {
                Some(kind) => self.complete(kind),
                None => self.abandon(),
            }
        }
        let input = crate::tiling::input(self.tiles, GRAMMAR);
        build(&input, self.events)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each character the grammar reads alone (`Reader::eat`) has its kind.
    #[test]
    fn punctuation_has_a_kind_each() {
        let mut kinds: Vec<K> = "()[]{},|.*:=<>".chars().map(punctuation).collect();
        assert!(!kinds.contains(&K::Other));
        let count = kinds.len();
        kinds.sort_by_key(|k| k.raw().0);
        kinds.dedup();
        assert_eq!(kinds.len(), count);
        assert_eq!(punctuation('('), K::LParen);
        assert_eq!(punctuation('>'), K::Gt);
        assert_eq!(punctuation('a'), K::Other);
    }
}
