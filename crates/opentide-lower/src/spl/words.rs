//! The words of an event's text in `search`: a word, a phrase, `TERM(x)` and `CASE(x)`.

use super::Lowering;
use super::cuts;
use super::expression::is;
use super::plain::{At, Directive};
use super::table::Table;
use crate::form::{Argument, Boxed, Choice, Op, Predicate, Term, Why};
use crate::words::{Case, Depends, Repeats, Truth, WordPart};

/// The minor breakers of `segmenters.conf`. Every other character is a major one, but for those
/// of [`in_word`]: `[ ] < > ( ) { } | ! ; , ' " * & ? +`, white space, control characters and
/// all beyond ASCII (measured).
const MINOR: &str = r"/:=@.$#%\_-";

/// Whether a character is no breaker.
// unproved(pending #5244)
fn in_word(c: char) -> bool {
    c.is_ascii_alphanumeric() || "^`~".contains(c)
}

/// Whether a text has a major breaker, so that no term of an event has it. A `*` is a wildcard.
// unproved(pending #5244)
fn is_cut(of: &str) -> bool {
    let coded = |(at, _)| {
        let rest = of.get(at..).unwrap_or_default().to_ascii_lowercase();
        CODES.iter().any(|code| rest.starts_with(code))
    };
    of.contains("--")
        || of.contains(|c| !(in_word(c) || MINOR.contains(c) || c == '*'))
        || of.match_indices('%').any(coded)
}

/// The major breakers of several characters, but for `--`. Each is one thing, in either letter
/// case: `20` is no word of `a%20b`, and `b` is one.
const CODES: [&str; 16] = [
    "%2520", "%2526", "%20", "%21", "%26", "%28", "%29", "%2b", "%2c", "%3a", "%3b", "%3d", "%5b",
    "%5d", "%7c", "%0a",
];

/// What a word of an event is, by what is looked for.
#[derive(Clone, Copy)]
enum Cut {
    /// Words with a breaker between them, a phrase: the text is compared, where one of
    /// [`CODES`] is no more than its characters. `cmd.exe` is not in `%20cmd.exe`.
    Written,
    /// One word: the index has it, where [`CODES`] part words.
    Indexed,
    /// `TERM(x)` with a minor breaker: what stands between two major breakers. A word right
    /// after one of [`CODES`] is glued to it, as the text is compared too.
    Term,
}

impl Cut {
    /// What the module calls it, and the pattern of one word.
    // unproved(pending #5244)
    fn tokenizer(self) -> (&'static str, &'static str) {
        match self {
            Self::Written => (cuts::WRITTEN_NAME, cuts::WRITTEN),
            Self::Indexed => (cuts::INDEXED_NAME, cuts::INDEXED),
            Self::Term => (cuts::TERM_NAME, cuts::TERM),
        }
    }
}

/// A text without the backslashes that Splunk drops: each takes the character after it.
// unproved(pending #5244)
pub(super) fn spoken(written: &str) -> String {
    let mut out = String::new();
    let mut rest = written.chars();
    while let Some(c) = rest.next() {
        out.push(if c == '\\' {
            rest.next().unwrap_or(c)
        } else {
            c
        });
    }
    out
}

impl Lowering<'_> {
    /// `TERM(x)` and `CASE(x)`.
    // unproved(pending #5237)
    pub(super) fn directive(&mut self, of: &Directive, at: &At, table: &Table) -> Predicate {
        let whole = of.is_term;
        match Self::inside(of) {
            // No word of an event has a major breaker in it, so Splunk finds nothing; `NOT TERM(a b)`
            // drops what has the phrase all the same (measured). Neither is a test of a word.
            Some(inside) if !(whole && is_cut(&inside)) => {
                if !whole {
                    return self.words(&inside, table, false, Case::Exact);
                }
                if !inside.contains(|c| MINOR.contains(c)) {
                    return self.words(&inside, table, false, Case::Ascii);
                }
                let term = self.words(&inside, table, true, Case::Ascii);
                // With a `*` it finds one or the other, by how the events were indexed (measured).
                let (start, end) = (inside.starts_with('*'), inside.ends_with('*'));
                if start && end || !(self.loose || start || end) {
                    return term;
                }
                // Under a `NOT` or an `OR` it finds what the phrase does (measured), and further
                // down too, unless Splunk moves it into the search that reads the index.
                let phrase = self.words(&inside, table, false, Case::Ascii);
                let only_splunk = self.unread(&of.text, at);
                Predicate::some_of(vec![term, Predicate::all(vec![phrase, only_splunk])])
            }
            _ => self.unread(&of.text, at),
        }
    }

    /// The text of a directive, without the quotes around it; `None` where a macro, a search, a
    /// quoted part makes it one that is not known here.
    // unproved(pending #5244)
    fn inside(of: &Directive) -> Option<String> {
        let written = of.inside.as_deref()?;
        let bare = written
            .strip_prefix('"')
            .and_then(|rest| rest.strip_suffix('"'))
            .unwrap_or(written);
        (!bare.contains(['"', '`'])).then(|| spoken(bare))
    }

    /// Words of the event's text.
    // unproved(pending #5244)
    pub(super) fn words(&mut self, of: &str, table: &Table, large: bool, case: Case) -> Predicate {
        if of.chars().all(|c| c == '*') {
            return Predicate::literal(Truth::True);
        }
        let start = of.starts_with('*');
        let end = of.ends_with('*');
        let inner = of.trim_matches('*');
        // Splunk writes these two as others in its index, and a `*` between two
        // letters crosses words nobody lists.
        if inner.contains('*') || (start && end) && inner.chars().any(char::is_whitespace) {
            let mut args = vec![
                Argument::Of(table.read("_raw")),
                Argument::Of(Term::text(of)),
            ];
            if matches!(case, Case::Exact) {
                args.push(Argument::Of(Term::text("CASE")));
            }
            let mut name = Boxed::new("search", Why::Unsupported, args);
            name.reads = Some(Depends::Args);
            name.same_answer = Some(Repeats::Always);
            return self.unsure(name);
        }
        // White space alone is no word, and is looked for as it is (measured).
        if start && end || inner.chars().all(char::is_whitespace) {
            return is(
                table.read("_raw"),
                Op::Contains(Choice::of(case)),
                Term::text(inner),
            );
        }
        let part = match (start, end) {
            (true, _) => WordPart::Suffix,
            (_, true) => WordPart::Prefix,
            _ => WordPart::Whole,
        };
        let cut = if large {
            Cut::Term
        } else if !start && inner.chars().all(in_word) {
            // With a `*` before it, a word would be found at the end of a code.
            Cut::Indexed
        } else {
            Cut::Written
        };
        let (name, pattern) = cut.tokenizer();
        self.session.tokenizer(name, pattern);
        is(
            table.read("_raw"),
            Op::Word(Choice::of(case), Choice::of(name), part),
            Term::text(inner),
        )
    }
}
