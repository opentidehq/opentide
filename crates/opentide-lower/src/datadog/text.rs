//! Free text and `*:`: searches of words, with and without wildcards.
//!
//! Verus: out of scope (rule 4): it reads the text of `rowan` nodes; what comes
//! out of it is what `crate::seal` lets through

use opentide_core::ByteSpan;

use crate::form::{Choice, Op, Predicate, Term, Why};
use crate::words::{Case, Dialect, Span, Truth, Wildcards, WordPart};

use super::scan::{self, Written};
use super::{Lowering, one_of};

/// What a search of words reads.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reads {
    /// Free text: the message and the attributes that stand for it.
    Text,
    /// `*:`: every value of the event.
    All,
    /// The message alone: what a wildcard of free text reads, and `message:`.
    Message,
}

impl Lowering<'_> {
    /// A term or a phrase that no field stands before.
    pub(super) fn free(&self, written: &Written, phrase: bool, at: ByteSpan) -> Predicate {
        if written.stars {
            return self.at(Predicate::literal(Truth::True), at);
        }
        if !phrase && written.kept.is_some() {
            // Quotes glued to a term group its text, or separate its words as
            // other punctuation does.
            let why = self.unknown("glued_quotes", None);
            let without = self.free(&written.without_quotes(), false, at);
            let with = self.free(&written.with_quotes(), false, at);
            return self.at(Predicate::open(&why, without, with), at);
        }
        if written.fuzzy {
            return self.boxed("~", Why::Closed, at);
        }
        if !phrase && !written.bangs.is_empty() {
            return self.free_bang(written, at);
        }
        if written.wild {
            return self.pattern(Reads::Message, written, at);
        }
        let test = self.words(Reads::Text, written, at);
        if phrase || written.glued_and || scan::words(&written.text) < 2 {
            return self.glued(test, written, at);
        }
        // Several words without quotes: side by side, or anywhere.
        let why = self.unknown("term_words", None);
        let all = self.cut(test.again(), WordPart::AllWords);
        self.at(Predicate::open(&why, test, all), at)
    }

    /// `a&&b` asks for both words, wherever they are.
    fn glued(&self, test: Predicate, written: &Written, at: ByteSpan) -> Predicate {
        // A search without a word has no words to cut.
        if written.glued_and && scan::words(&written.text) > 0 {
            let test = self.cut(test, WordPart::AllWords);
            return self.at(test, at);
        }
        test
    }

    fn cut(&self, test: Predicate, part: WordPart) -> Predicate {
        test.with("part", part)
    }

    fn free_bang(&self, written: &Written, at: ByteSpan) -> Predicate {
        let Some((value, rest)) = scan::around_bang(written) else {
            return self.boxed("!", Why::Closed, at);
        };
        let has = self.free(&value, false, at);
        let other = self.free(&rest, false, at);
        let not = self.not(other, at);
        self.at(Predicate::all(vec![has, not]), at)
    }

    /// The letter case of a search: ignored, beyond ASCII as far as nobody
    /// says.
    fn case(&self, text: &str) -> Choice<Case> {
        let beyond = text
            .chars()
            .any(|c| !c.is_ascii() && (c.is_lowercase() || c.is_uppercase()));
        if beyond {
            let why = self.unknown("free_text_case", None);
            Choice::open(&why, Case::Ascii, Case::Simple)
        } else {
            Choice::of(Case::Simple)
        }
    }

    /// A search of some words that are next to each other.
    fn words(&self, reads: Reads, written: &Written, at: ByteSpan) -> Predicate {
        if scan::words(&written.text) == 0 {
            // A value without a word: nothing, or everything with a text.
            let why = self.unknown("no_words", None);
            let nothing = self.at(Predicate::literal(Truth::False), at);
            let any = if reads == Reads::All {
                Predicate::literal(Truth::True)
            } else {
                let field = self.term_at(Term::field("message", None), at);
                Predicate::present(field)
            };
            let any = self.at(any, at);
            return self.at(Predicate::open(&why, nothing, any), at);
        }
        let value = self.term_at(Term::text(&written.text), at);
        let row = if reads == Reads::All {
            "all_attributes"
        } else {
            "words"
        };
        let Some(mut test) = self.row("text", row, vec![value]) else {
            return self.boxed("text", Why::Unsupported, at);
        };
        if reads == Reads::Message {
            test = test.with("test", self.term_at(Term::field("message", None), at));
        }
        self.at(test.with("case", self.case(&written.text)), at)
    }

    /// `message:` read as a search of the message's words.
    pub(super) fn message(&self, values: &[Written], at: ByteSpan) -> Predicate {
        let mut tests: Vec<Predicate> = values
            .iter()
            .map(|written| {
                if written.wild {
                    self.pattern(Reads::Message, written, at)
                } else {
                    self.words(Reads::Message, written, at)
                }
            })
            .collect();
        match tests.len() {
            1 => tests.remove(0),
            _ => self.at(Predicate::some_of(tests), at),
        }
    }

    /// `*:` with a value or a list of values.
    pub(super) fn search(&self, values: &[Written], at: ByteSpan) -> Predicate {
        let mut tests: Vec<Predicate> = values
            .iter()
            .map(|written| {
                if written.wild {
                    self.pattern(Reads::All, written, at)
                } else {
                    self.words(Reads::All, written, at)
                }
            })
            .collect();
        match tests.len() {
            1 => tests.remove(0),
            _ => self.at(Predicate::some_of(tests), at),
        }
    }

    /// The text that a pattern reads, whole.
    fn whole(&self, reads: Reads, at: ByteSpan) -> Term {
        let of = if reads == Reads::All {
            // A number is searched as its text.
            Term::call("cast", vec![Term::row()])
                .with("to", "string")
                .with("lists", "each")
        } else {
            Term::field("message", None)
        };
        self.term_at(of, at)
    }

    /// Every word of what a pattern reads.
    fn each_word(&self, reads: Reads, at: ByteSpan) -> Term {
        let mut of = Term::call("capture", vec![self.whole(reads, at)])
            .with("pattern", scan::WORD)
            .with("dialect", "oniguruma")
            .with("case", "exact")
            .with("all", true);
        if reads == Reads::All {
            of = of.with("lists", "each");
        }
        self.term_at(of, at)
    }

    /// A term with wildcards.
    fn pattern(&self, reads: Reads, written: &Written, at: ByteSpan) -> Predicate {
        let any_character = self.wildcards(reads, written, at);
        if !written.question || written.double {
            return any_character;
        }
        // `?` for a letter or a digit is not said.
        let why = self.unknown("question_mark", None);
        let inner = scan::regex(&written.pattern, r"\w*", r"[\W_]");
        let pattern = format!(r"(?:^|\W){inner}(?:\W|$)");
        let special = self.regex(self.whole(reads, at), &pattern, written, at);
        self.at(Predicate::open(&why, any_character, special), at)
    }

    /// What a pattern's `*` and `?` match, `?` being any character.
    fn wildcards(&self, reads: Reads, written: &Written, at: ByteSpan) -> Predicate {
        // An escaped space joins words; the query's own spaces ended the term.
        let segments: Vec<&str> = written
            .pattern
            .split(' ')
            .filter(|s| !s.is_empty())
            .collect();
        let read: Vec<(Vec<String>, bool)> = segments.iter().map(|s| scan::pieces(s)).collect();
        // The pattern anywhere in the whole text.
        let anywhere = || {
            let pattern = format!("*{}*", written.pattern);
            self.glob(self.whole(reads, at), &pattern, written, at)
        };
        if written.double {
            let why = self.unknown("double_star", None);
            let inner = scan::regex(&written.pattern, ".*", r"[\W_]");
            let pattern = format!(r"(?:^|\W){inner}(?:\W|$)");
            let at_words = self.regex(self.whole(reads, at), &pattern, written, at);
            let anywhere = anywhere();
            return self.at(Predicate::open(&why, anywhere, at_words), at);
        }
        if segments.is_empty() {
            return anywhere();
        }
        let by_words = self.in_a_row(reads, &segments, written, at);
        if read.iter().all(|(_, whole)| *whole) {
            return by_words;
        }
        // The pattern is one of a word as it stands, or is cut at its
        // separators as the page says of a query, or is one of the whole text.
        let mut pieces: Vec<String> = read.into_iter().flat_map(|(pieces, _)| pieces).collect();
        let lone = |piece: Option<&String>| piece.is_some_and(|p| p == "*");
        // A `*` alone at an end asks for nothing.
        while lone(pieces.last()) {
            pieces.pop();
        }
        while lone(pieces.first()) {
            pieces.remove(0);
        }
        let why = self.unknown("wildcard_separators", None);
        let anywhere = anywhere();
        if pieces.is_empty() {
            let nothing = by_words.again();
            return self.at(one_of(&why, vec![by_words, nothing, anywhere]), at);
        }
        let pieces: Vec<&str> = pieces.iter().map(String::as_str).collect();
        let cut = self.in_a_row(reads, &pieces, written, at);
        self.at(one_of(&why, vec![by_words, cut, anywhere]), at)
    }

    /// Words that follow each other, each matching its pattern.
    fn in_a_row(
        &self,
        reads: Reads,
        patterns: &[&str],
        written: &Written,
        at: ByteSpan,
    ) -> Predicate {
        if let [one] = patterns {
            return self.glob(self.each_word(reads, at), one, written, at);
        }
        let each: Vec<String> = patterns
            .iter()
            .map(|s| scan::regex(s, "[^ ]*", "[^ ]"))
            .collect();
        let pattern = format!("(?:^| ){}(?: |$)", each.join(" "));
        let joined = Term::call("join", vec![self.each_word(reads, at), Term::text(" ")]);
        let joined = self.term_at(joined, at);
        self.regex(joined, &pattern, written, at)
    }

    fn glob(&self, of: Term, pattern: &str, written: &Written, at: ByteSpan) -> Predicate {
        let value = self.term_at(Term::text(pattern), at);
        let op = Op::Glob(self.case(&written.text), Wildcards::StarMark);
        self.at(Predicate::test(of, op, vec![value], Truth::False), at)
    }

    fn regex(&self, of: Term, pattern: &str, written: &Written, at: ByteSpan) -> Predicate {
        let value = self.term_at(Term::text(pattern), at);
        let op = Op::Regex(self.case(&written.text), Dialect::Re2, "s", Span::Part);
        self.at(Predicate::test(of, op, vec![value], Truth::False), at)
    }
}
