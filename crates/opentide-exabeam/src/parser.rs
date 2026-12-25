//! The Exabeam Query Language's grammar: the one parse of a query, into a
//! lossless rowan tree on [`opentide_parse`] (#1612).
//!
//! Exabeam publishes no grammar and no parser. The reference checker of
//! opentidehq/specifications' exabeam-1.0 reads a query character by
//! character, and its verdict on every conformance query is recorded
//! (`crates/testdata/conformance/exabeam/reference.json`). This grammar reads
//! a query as that checker does, step for step: the tree's first error is the
//! checker's, with its message and offset ([`Parsed::error`]), and the tree's
//! tokens are the checker's tokens. The checks ([`crate::check`]) and the
//! highlighting ([`crate::highlight`]) read the tree.
//!
//! Where a token ends depends on what the grammar expects there (`a-b:c` is a
//! field and its value, `a-b` alone free text; `[1"x TO 2]` has the bound
//! `1"x`), so the grammar reads each token from the text with the scanners of
//! [`crate::scan`], where it expects one, and records it as a lexeme and an
//! event ([`crate::tree`]); [`opentide_parse::build`] replays them into the
//! tree. The blanks between tokens are trivia.
//!
//! The checker stops at its first error. So does the grammar: the rest of the
//! text goes into one error node, cut into the context-free lexer's pieces
//! ([`crate::lexer::lex`]), which the highlighting still reads. A query that
//! starts with `/` is not read at all (`exabeam_leading_slash`): its text is
//! an error node with no error.
//!
//! A run of `AND` (or `OR`) is one flat node, so a 20,000-term chain is not
//! 20,000 levels deep. Groups and `NOT`s nest at most
//! [`MAX_DEPTH`] levels, and a `FOREACH` holds no other.

#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::scan::{self, Class};
#[cfg(verus_keep_ghost)]
use crate::scan::{at, boundary, lemma_at, lemma_run, lemma_words};
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use crate::tree::{Tree, punctuation};
use opentide_parse::{Grammar, LastParse, Parse, debug_errors, debug_tree};
#[cfg(verus_keep_ghost)]
use opentide_spec::{lemma_boundary_ends, utf8_len};
use std::rc::Rc;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::is_ascii_chars;

/// Groups and `NOT`s nested deeper than this are a parse error,
/// so a query cannot exhaust the stack. The reference checker's own recursion
/// limit falls near 200 levels.
#[verus_verify]
pub(crate) const MAX_DEPTH: usize = 200;

/// The clause keywords, in the order a statement takes them.
pub(crate) const CLAUSES: [&str; 7] = [
    "SELECT", "FROM", "WHERE", "AS", "GROUP-BY", "ORDER-BY", "LIMIT",
];
/// The tree's kinds for the toolkit: its end, its error node and its trivia.
#[expect(
    clippy::cast_possible_truncation,
    reason = "MAX_DEPTH is 200: it fits a u32"
)]
pub(crate) const GRAMMAR: Grammar = Grammar {
    eof: K::Eof.raw(),
    error: K::Error.raw(),
    trivia: K::set(&[K::Whitespace]),
    max_depth: MAX_DEPTH as u32,
};

/// The first error: what the reference checker says, and the byte offset it
/// says it at.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ParseError {
    pub(crate) message: String,
    pub(crate) pos: usize,
    /// Whether it names a limit of this parser, not of the grammar.
    pub(crate) limit: bool,
}

type Read = Result<(), ParseError>;

/// An error at `pos` where the grammar refuses the text.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r matches Err(e) && !e.limit)]
fn fail(message: &str, pos: usize) -> Read {
    refuse(message.to_owned(), pos)
}

/// [`fail`] with a message that quotes the text, `before` it and `after`.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r matches Err(e) && !e.limit)]
fn fail_at(before: &str, text: &str, start: usize, end: usize, after: &str) -> Read {
    refuse(
        format!("{before}`{}`{after}", crate::lexer::span(text, start, end)),
        start,
    )
}

#[verus_verify(external_body)]
#[verus_spec(r => ensures r matches Err(e) && !e.limit)]
fn refuse(message: String, pos: usize) -> Read {
    Err(ParseError {
        message,
        pos,
        limit: false,
    })
}

#[verus_verify(external_body)]
#[verus_spec(r => ensures r matches Err(e) && !e.limit)]
fn expected(ch: char, pos: usize) -> Read {
    refuse(format!("expected `{ch}`"), pos)
}

/// The error past [`MAX_DEPTH`], the one that names a limit: `depth` is how
/// deep the grammar is there.
#[verus_verify(external_body)]
#[verus_spec(r =>
    requires
        depth >= MAX_DEPTH,
    ensures
        r matches Err(e) && e.limit,
)]
fn too_deep(pos: usize, depth: usize) -> Read {
    debug_assert!(depth >= MAX_DEPTH, "{depth} levels are no limit");
    Err(ParseError {
        message: format!("nesting deeper than {MAX_DEPTH} levels"),
        pos,
        limit: true,
    })
}

/// A query's tree, its parse and its first error.
pub(crate) struct Parsed {
    pub(crate) root: SyntaxNode,
    pub(crate) parse: Parse,
    pub(crate) error: Option<ParseError>,
}

/// The parse of `source`, shared by the queries on one text: the last parse
/// on this thread is kept.
pub(crate) fn parse_memo(source: &str) -> Rc<Parsed> {
    thread_local! {
        static LAST: LastParse<Parsed> = const { LastParse::new() };
    }
    LAST.with(|last| last.get(source, parse))
}

#[cfg(test)]
thread_local! {
    /// The parses on this thread: [`parses`].
    static PARSES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many texts were parsed on this thread (a work count, ADR 0014 §7).
#[cfg(test)]
pub(crate) fn parses() -> usize {
    PARSES.get()
}

/// Parses `source`.
pub(crate) fn parse(source: &str) -> Parsed {
    #[cfg(test)]
    PARSES.set(PARSES.get() + 1);
    let (tree, error) = read(source);
    let parse = tree.finish(error.as_ref());
    debug_assert_eq!(
        parse.errors.is_empty(),
        error.is_none(),
        "the tree has the grammar's verdict"
    );
    Parsed {
        root: SyntaxNode::new_root(parse.green.clone()),
        parse,
        error,
    }
}

/// `source`'s tree and its errors as text, for snapshots.
#[must_use]
pub fn debug_parse(source: &str) -> String {
    let parsed = parse(source);
    let mut out = debug_tree(&parsed.root, K::name);
    let errors = debug_errors(&parsed.parse.errors, |k| K::from_raw(k).name());
    if let Some(err) = &parsed.error {
        out.push_str("errors:\n");
        out.push_str(&format!("{}: {}\n", err.pos, err.message));
    } else if !errors.is_empty() {
        out.push_str("errors:\n");
        out.push_str(&errors);
    }
    out
}

/// Whether the tree has an error in `source`: the parse error the analysis
/// reports, under the `search` profile.
#[must_use]
pub fn tree_has_error(source: &str) -> bool {
    !parse_memo(source).parse.errors.is_empty()
}

/// The tree of `source` when it parses without an error, `None` otherwise: a broken tree's parts
/// are not certain. For `opentide-analysis`'s backtest classification, which reads the tree and
/// never the text. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn syntax_tree(source: &str) -> Option<SyntaxNode> {
    let parsed = parse_memo(source);
    parsed.parse.errors.is_empty().then(|| parsed.root.clone())
}

/// The grammar's cursor over the text, and what it records.
#[verus_verify]
struct Reader<'a> {
    text: &'a str,
    /// A char boundary of the text, in the blanks before the next token or
    /// past them.
    pos: usize,
    /// How many groups and `NOT`s are open.
    depth: usize,
    tree: Tree<'a>,
}

verus! {

impl Reader<'_> {
    /// The next character that is no blank, counted from the text's start: where
    /// the grammar is.
    spec fn cur(self) -> int {
        g::after(self.text@, at(self.text@, self.pos))
    }

    spec fn wf(self) -> bool {
        boundary(self.text@, self.pos)
    }

    /// Whether the blanks before the next token are behind.
    spec fn settled(self) -> bool {
        self.wf() && at(self.text@, self.pos) == self.cur()
    }

    /// Whether the grammar is where it was in `old`.
    spec fn still(self, old: Self) -> bool {
        self.settled() && self.text == old.text && self.depth == old.depth && self.cur()
            == old.cur()
    }

    /// Whether the grammar went on from `old`.
    spec fn onward(self, old: Self) -> bool {
        self.wf() && self.text == old.text && self.depth == old.depth && old.cur() < self.cur()
    }

    /// Whether the cursor is at `end`, the end of a word that starts at the
    /// grammar's place in `old`.
    spec fn word(self, end: usize) -> bool {
        self.settled() && boundary(self.text@, end) && self.pos < end
    }

    /// How much text is left.
    spec fn left(self) -> nat {
        g::left(self.text@, self.cur())
    }
}

/// Whether a function read what `rule` reads: it ends where the rule does,
/// past a character, or it fails where the rule refuses the text, or at the
/// nesting limit.
spec fn reads(old: Reader<'_>, new: Reader<'_>, result: Read, rule: Option<int>) -> bool {
    match result {
        Ok(_) => new.onward(old) && rule == Some(new.cur()),
        Err(e) => rule is None || e.limit,
    }
}

/// Where the grammar is in a text, and past the blanks at `pos`.
proof fn lemma_cur(t: Seq<char>, pos: usize)
    requires
        boundary(t, pos),
    ensures
        0 <= at(t, pos) <= g::after(t, at(t, pos)) <= t.len(),
        g::after(t, g::after(t, at(t, pos))) == g::after(t, at(t, pos)),
{
    lemma_at(t, pos, pos);
    lemma_run(t, at(t, pos), Class::Blank);
}

} // verus!

/// What a statement's last clause was: a filter with no `WHERE` stands first
/// or right after `FROM`.
#[verus_verify]
#[derive(Clone, Copy)]
pub enum Last {
    Nothing,
    From,
    Other,
}

/// Reads `source`: what it is made of, and the first error. No error means
/// that the grammar accepts it, or that it starts with a `/`, which is not
/// read; an error means that the grammar refuses it, or names a limit.
#[verus_spec(r =>
    ensures
        r.1 is None ==> g::accepts(source@) || g::slash(source@),
        r.1 matches Some(e) ==> !g::accepts(source@) && !g::slash(source@) || e.limit,
)]
fn read(source: &str) -> (Tree<'_>, Option<ParseError>) {
    let mut r = Reader {
        text: source,
        pos: 0,
        depth: 0,
        tree: Tree::new(source),
    };
    proof! {
        lemma_boundary_ends(source@);
        lemma_cur(source@, 0);
    }
    r.tree.start(K::SourceFile);
    let result = r.top();
    (r.tree, result.err())
}

#[verus_verify]
impl Reader<'_> {
    // -- low level ------------------------------------------------------------

    /// Past the blanks at the cursor.
    #[verus_spec(requires old(self).wf(), ensures final(self).still(*old(self)))]
    fn ws(&mut self) {
        proof! { lemma_cur(self.text@, self.pos); }
        self.pos = scan::run(self.text, self.pos, Class::Blank);
        proof! { lemma_cur(self.text@, self.pos); }
    }

    /// Whether the next token starts with `c`.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).still(*old(self)),
            r == g::on(final(self).text@, final(self).cur(), c),
    )]
    fn at(&mut self, c: char) -> bool {
        self.ws();
        scan::on(self.text, self.pos, c)
    }

    /// Whether the next token is a string.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).still(*old(self)),
            r == g::quote(final(self).text@, final(self).cur()),
    )]
    fn at_quote(&mut self) -> bool {
        self.at('"') || self.at('\'')
    }

    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).still(*old(self)),
            r == (final(self).cur() >= final(self).text@.len()),
    )]
    fn at_end(&mut self) -> bool {
        self.ws();
        proof! { lemma_at(self.text@, self.pos, self.pos); }
        self.pos >= scan::text_len(self.text)
    }

    /// The end of `word` when it is the next token, whole.
    #[verus_spec(r =>
        requires
            old(self).wf(),
            is_ascii_chars(word@),
        ensures
            final(self).still(*old(self)),
            r is Some <==> g::word_at(final(self).text@, final(self).cur(), word@),
            r matches Some(e) ==> boundary(final(self).text@, e) && at(final(self).text@, e)
                == final(self).cur() + word@.len(),
    )]
    fn keyword(&mut self, word: &str) -> Option<usize> {
        self.ws();
        if scan::word_at(self.text, self.pos, word) {
            proof! { vstd::utf8::is_ascii_chars_encode_utf8(word@); }
            Some(self.pos + word.len())
        } else {
            None
        }
    }

    /// Reads the token of `kind` from the cursor to `end`.
    #[verus_spec(
        requires
            old(self).word(end),
        ensures
            final(self).onward(*old(self)),
            final(self).cur() == g::after(old(self).text@, at(old(self).text@, end)),
    )]
    fn bump(&mut self, kind: K, end: usize) {
        self.tree.token(kind, self.pos, end);
        proof! {
            lemma_at(self.text@, self.pos, end);
            lemma_cur(self.text@, end);
        }
        self.pos = end;
    }

    /// Reads the name from the cursor to `end`, in a node of `kind`.
    #[verus_spec(
        requires
            old(self).word(end),
        ensures
            final(self).onward(*old(self)),
            final(self).cur() == g::after(old(self).text@, at(old(self).text@, end)),
    )]
    fn name(&mut self, kind: K, end: usize) {
        self.tree.start(kind);
        self.bump(K::Word, end);
        self.tree.complete(kind);
    }

    /// Reads `word` when it is the next token.
    #[verus_spec(r =>
        requires
            old(self).wf(),
            is_ascii_chars(word@),
            word@.len() > 0,
        ensures
            r ==> final(self).onward(*old(self)) && g::keyword(old(self).text@, old(self).cur(), word@)
                == Some(final(self).cur()),
            !r ==> final(self).still(*old(self)) && g::keyword(old(self).text@, old(self).cur(), word@)
                is None,
    )]
    fn take(&mut self, word: &str) -> bool {
        match self.keyword(word) {
            Some(end) => {
                proof! { lemma_at(self.text@, self.pos, end); }
                self.bump(K::Keyword, end);
                true
            }
            None => false,
        }
    }

    /// Reads the character `c` when it is the next token.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            r ==> final(self).onward(*old(self)) && g::lit(old(self).text@, old(self).cur(), c) == Some(
                final(self).cur(),
            ),
            !r ==> final(self).still(*old(self)) && g::lit(old(self).text@, old(self).cur(), c) is None,
    )]
    fn eat(&mut self, c: char) -> bool {
        self.ws();
        match scan::next_char(self.text, self.pos) {
            Some((found, end)) if found == c => {
                self.bump(punctuation(c), end);
                true
            }
            _ => false,
        }
    }

    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            reads(*old(self), *final(self), r, g::lit(old(self).text@, old(self).cur(), c)),
    )]
    fn expect(&mut self, c: char) -> Read {
        if self.eat(c) {
            Ok(())
        } else {
            expected(c, self.pos)
        }
    }

    /// A quoted string.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            reads(*old(self), *final(self), r, g::string(old(self).text@, old(self).cur())),
    )]
    fn string(&mut self) -> Read {
        self.ws();
        match scan::string_end(self.text, self.pos) {
            Some(end) => {
                self.bump(K::String, end);
                Ok(())
            }
            None => fail("unterminated string", self.pos),
        }
    }

    /// The end of the field's name that is the next token, where a statement or
    /// a call takes one.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).still(*old(self)),
            r matches Some(e) ==> final(self).word(e),
            g::column_end(final(self).text@, final(self).cur()) == match r {
                Some(e) => Some(at(final(self).text@, e)),
                None => None,
            },
    )]
    fn column_end(&mut self) -> Option<usize> {
        self.ws();
        let end = scan::field_end(self.text, self.pos)?;
        if scan::hyphen_word(self.text, self.pos) || scan::boolean(self.text, self.pos, end) {
            None
        } else {
            Some(end)
        }
    }

    /// A field's name, where a statement or a call takes one; `message` when
    /// there is none.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            reads(*old(self), *final(self), r, g::column_name(old(self).text@, old(self).cur())),
    )]
    fn column_name(&mut self, message: &str) -> Read {
        match self.column_end() {
            Some(end) => {
                self.name(K::FieldName, end);
                Ok(())
            }
            None => fail(message, self.pos),
        }
    }

    // -- entry ----------------------------------------------------------------

    #[verus_spec(r =>
        requires
            old(self).pos == 0,
            old(self).depth == 0,
        ensures
            r is Ok ==> g::accepts(old(self).text@) || g::slash(old(self).text@),
            r matches Err(e) ==> !g::accepts(old(self).text@) && !g::slash(old(self).text@) || e.limit,
    )]
    fn top(&mut self) -> Read {
        proof! {
            lemma_boundary_ends(self.text@);
            lemma_cur(self.text@, self.pos);
        }
        if self.at_end() {
            // An empty search queries every log; an empty sequence query is
            // the `rule` profile's error (`crate::check`).
            return Ok(());
        }
        if self.at('/') {
            self.tree.unread();
            return Ok(());
        }
        if scan::is_advanced(self.text, self.pos) {
            self.advanced()?;
        } else {
            self.tree.start(K::Filter);
            self.or_expr(false)?;
            self.tree.complete(K::Filter);
        }
        proof! { lemma_cur(self.text@, self.pos); }
        if !self.at_end() {
            let end = match scan::next_char(self.text, self.pos) {
                Some((_, end)) => end,
                None => self.pos,
            };
            return fail_at("unexpected ", self.text, self.pos, end, "");
        }
        Ok(())
    }

    // -- filter ---------------------------------------------------------------

    /// Whether a filter ends here; in a statement (`stop`), at a clause too.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).still(*old(self)),
            r == g::at_stop(final(self).text@, final(self).cur(), stop),
    )]
    fn at_stop(&mut self, stop: bool) -> bool {
        self.at_end()
            || self.at(')')
            || self.at(']')
            || self.at('|')
            || (stop && scan::clause_at(self.text, self.pos))
    }

    /// Chains of terms joined by `OR`.
    #[verus_spec(r =>
        requires
            old(self).wf(),
            old(self).depth <= MAX_DEPTH,
        ensures
            reads(*old(self), *final(self), r, g::or_expr(old(self).text@, old(self).cur(), stop)),
        decreases old(self).left(), 5nat,
    )]
    fn or_expr(&mut self, stop: bool) -> Read {
        proof! {
            lemma_words();
            lemma_cur(self.text@, self.pos);
        }
        self.tree.chain();
        self.and_expr(stop)?;
        proof! { lemma_cur(self.text@, self.pos); }
        let mut chained = false;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.onward(*old(self)),
                old(self).wf(),
                0 <= old(self).cur() < self.cur() <= self.text@.len(),
                self.depth <= MAX_DEPTH,
                is_ascii_chars("or"@) && "or"@.len() == 2,
                g::or_expr(self.text@, old(self).cur(), stop) == g::ors(self.text@, self.cur(), stop),
            ensures
                self.onward(*old(self)),
                g::or_expr(self.text@, old(self).cur(), stop) == Some(self.cur()),
            decreases self.left(),
        ))]
        loop {
            if !self.take("or") {
                break;
            }
            proof! { lemma_cur(self.text@, self.pos); }
            self.tree.commit(K::OrExpression);
            self.and_expr(stop)?;
            proof! { lemma_cur(self.text@, self.pos); }
            chained = true;
        }
        if chained {
            self.tree.complete(K::OrExpression);
        } else {
            self.tree.abandon();
        }
        Ok(())
    }

    /// Terms joined by `AND`, or side by side.
    #[verus_spec(r =>
        requires
            old(self).wf(),
            old(self).depth <= MAX_DEPTH,
        ensures
            reads(*old(self), *final(self), r, g::and_expr(old(self).text@, old(self).cur(), stop)),
        decreases old(self).left(), 4nat,
    )]
    fn and_expr(&mut self, stop: bool) -> Read {
        proof! {
            lemma_words();
            lemma_cur(self.text@, self.pos);
        }
        self.tree.chain();
        self.unary(stop)?;
        proof! { lemma_cur(self.text@, self.pos); }
        let mut chained = false;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.onward(*old(self)),
                old(self).wf(),
                0 <= old(self).cur() < self.cur() <= self.text@.len(),
                self.depth <= MAX_DEPTH,
                is_ascii_chars("and"@) && "and"@.len() == 3,
                is_ascii_chars("or"@),
                g::and_expr(self.text@, old(self).cur(), stop) == g::ands(
                    self.text@,
                    self.cur(),
                    stop,
                ),
            ensures
                self.onward(*old(self)),
                g::and_expr(self.text@, old(self).cur(), stop) == Some(self.cur()),
            decreases self.left(),
        ))]
        loop {
            if !self.take("and") && (self.at_stop(stop) || self.keyword("or").is_some()) {
                break;
            }
            proof! { lemma_cur(self.text@, self.pos); }
            self.tree.commit(K::AndExpression);
            self.unary(stop)?;
            proof! { lemma_cur(self.text@, self.pos); }
            chained = true;
        }
        if chained {
            self.tree.complete(K::AndExpression);
        } else {
            self.tree.abandon();
        }
        Ok(())
    }

    /// `NOT` then a term, one node a `NOT`.
    #[verus_spec(r =>
        requires
            old(self).wf(),
            old(self).depth <= MAX_DEPTH,
        ensures
            reads(*old(self), *final(self), r, g::unary(old(self).text@, old(self).cur(), stop)),
        decreases old(self).left(), 3nat,
    )]
    fn unary(&mut self, stop: bool) -> Read {
        proof! {
            lemma_words();
            lemma_cur(self.text@, self.pos);
        }
        if self.depth >= MAX_DEPTH {
            return too_deep(self.pos, self.depth);
        }
        self.depth += 1;
        if let Some(end) = self.keyword("not") {
            proof! { lemma_at(self.text@, self.pos, end); }
            self.tree.start(K::NotExpression);
            self.bump(K::Keyword, end);
            proof! { lemma_cur(self.text@, self.pos); }
            self.unary(stop)?;
            self.tree.complete(K::NotExpression);
        } else {
            self.primary(stop)?;
        }
        self.depth -= 1;
        Ok(())
    }

    /// A group, or a term.
    #[verus_spec(r =>
        requires
            old(self).wf(),
            old(self).depth <= MAX_DEPTH,
        ensures
            reads(*old(self), *final(self), r, g::primary(old(self).text@, old(self).cur(), stop)),
        decreases old(self).left(), 2nat,
    )]
    fn primary(&mut self, stop: bool) -> Read {
        proof! { lemma_cur(self.text@, self.pos); }
        if !self.at('(') {
            return self.term(stop);
        }
        self.tree.start(K::Group);
        self.expect('(')?;
        proof! { lemma_cur(self.text@, self.pos); }
        self.or_expr(false)?;
        self.expect(')')?;
        self.tree.complete(K::Group);
        Ok(())
    }

    /// One term: in a statement (`stop`), a clause's keyword is none.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            reads(*old(self), *final(self), r, g::term(old(self).text@, old(self).cur(), stop)),
    )]
    fn term(&mut self, stop: bool) -> Read {
        proof! {
            reveal(g::term);
            lemma_words();
            lemma_cur(self.text@, self.pos);
        }
        if self.at_end() {
            return fail("expected a term", self.pos);
        }
        if self.at_quote() {
            self.tree.start(K::FreeText);
            self.string()?;
            self.tree.complete(K::FreeText);
            return Ok(());
        }
        let star = match scan::next_char(self.text, self.pos) {
            Some(('*', end)) if scan::run(self.text, end, Class::Bare) == end => Some(end),
            _ => None,
        };
        if let Some(end) = star {
            self.tree.start(K::FreeText);
            self.bump(K::Star, end);
            self.tree.complete(K::FreeText);
            return Ok(());
        }
        if scan::word_at(self.text, self.pos, "and")
            || scan::word_at(self.text, self.pos, "or")
            || scan::word_at(self.text, self.pos, "not")
        {
            return self.missing_operand();
        }
        if let Some(end) = scan::field_end(self.text, self.pos) {
            let next = scan::run(self.text, end, Class::Blank);
            if scan::on(self.text, next, '(') && !scan::hyphen(self.text, self.pos, end) {
                return self.call(end);
            }
            if scan::operator_at(self.text, next) {
                return self.field_term(end, stop);
            }
            if scan::word_at(self.text, next, "in") {
                return self.context_term(end);
            }
        }
        self.free_text(stop)
    }

    /// An operator where a term should be.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r matches Err(e) && !e.limit)]
    fn missing_operand(&self) -> Read {
        let end = scan::run(self.text, self.pos, Class::Name);
        fail_at(
            "",
            self.text,
            self.pos,
            end,
            " is an operator, not a term: an operand is missing",
        )
    }

    /// Free text: a bare word.
    #[verus_spec(r =>
        requires
            old(self).settled(),
        ensures
            reads(*old(self), *final(self), r, g::free_text(old(self).text@, old(self).cur(), stop)),
    )]
    fn free_text(&mut self, stop: bool) -> Read {
        proof! { reveal(g::free_text); }
        let end = scan::run(self.text, self.pos, Class::Bare);
        proof! { lemma_at(self.text@, self.pos, end); }
        if end == self.pos {
            let end = match scan::next_char(self.text, self.pos) {
                Some((_, end)) => end,
                None => self.pos,
            };
            return fail_at("unexpected ", self.text, self.pos, end, "");
        }
        if scan::operator_word(self.text, self.pos, end) {
            return self.missing_operand();
        }
        if stop && scan::clause_word(self.text, self.pos, end) {
            return fail_at(
                "",
                self.text,
                self.pos,
                end,
                " starts a clause: an operand is missing before it",
            );
        }
        self.tree.start(K::FreeText);
        self.bump(K::Word, end);
        self.tree.complete(K::FreeText);
        Ok(())
    }

    /// A field up to `field`, its operator and its value.
    #[verus_spec(r =>
        requires
            old(self).word(field),
            g::operator_at(
                old(self).text@,
                g::after(old(self).text@, at(old(self).text@, field)),
            ),
        ensures
            reads(*old(self), *final(self), r, g::field_term(
                old(self).text@,
                g::after(old(self).text@, at(old(self).text@, field)),
                stop,
            )),
    )]
    fn field_term(&mut self, field: usize, stop: bool) -> Read {
        proof! { reveal(g::field_term); }
        self.tree.start(K::FieldTerm);
        self.name(K::FieldName, field);
        self.ws();
        let Some((c, one)) = scan::next_char(self.text, self.pos) else {
            return fail("expected an operator", self.pos);
        };
        let two = scan::next_char(self.text, one);
        if (c == '=' || c == '!') && matches!(two, Some(('=', _))) {
            let Some((_, end)) = two else {
                return fail("expected an operator", self.pos);
            };
            self.bump(if c == '=' { K::EqEq } else { K::NotEqual }, end);
            self.value(stop)?;
        } else {
            if c == ':' || c == '=' {
                self.bump(punctuation(c), one);
                self.ws();
            }
            if self.compare_op() {
                self.scalar(true)?;
            } else {
                self.value(stop)?;
            }
        }
        self.tree.complete(K::FieldTerm);
        Ok(())
    }

    /// Reads `<`, `>`, `<=` or `>=` when it is the next token.
    #[verus_spec(r =>
        requires
            old(self).settled(),
        ensures
            r ==> final(self).onward(*old(self)) && g::past(
                old(self).text@,
                g::compare_op(old(self).text@, old(self).cur()),
            ) == Some(final(self).cur()),
            !r ==> final(self).still(*old(self)) && g::compare_op(old(self).text@, old(self).cur())
                is None,
    )]
    fn compare_op(&mut self) -> bool {
        let Some((c, one)) = scan::next_char(self.text, self.pos) else {
            return false;
        };
        if c != '<' && c != '>' {
            return false;
        }
        match scan::next_char(self.text, one) {
            Some(('=', two)) => {
                proof! { lemma_at(self.text@, self.pos, two); }
                self.bump(if c == '<' { K::LtEq } else { K::GtEq }, two);
            }
            _ => self.bump(punctuation(c), one),
        }
        true
    }

    /// A field up to `field`, `IN` and a context table.
    #[verus_spec(r =>
        requires
            old(self).word(field),
        ensures
            reads(*old(self), *final(self), r, g::context_term(
                old(self).text@,
                g::after(old(self).text@, at(old(self).text@, field)),
            )),
    )]
    fn context_term(&mut self, field: usize) -> Read {
        proof! {
            reveal(g::context_term);
            lemma_words();
        }
        self.tree.start(K::ContextTerm);
        self.name(K::FieldName, field);
        if !self.take("in") {
            return expected('I', self.pos);
        }
        if !self.at_quote() {
            return fail("IN takes a context table name in double quotes", self.pos);
        }
        self.tree.start(K::ContextTable);
        self.string()?;
        self.tree.complete(K::ContextTable);
        if self.eat('.') {
            if !self.at_quote() {
                return fail("a context table column is a quoted name", self.pos);
            }
            self.tree.start(K::ContextTable);
            self.string()?;
            self.tree.complete(K::ContextTable);
        }
        self.tree.complete(K::ContextTerm);
        Ok(())
    }

    /// A field term's value after `:`, `=`, `==` or `!=`: in a statement
    /// (`stop`), a clause's keyword is none.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            reads(*old(self), *final(self), r, g::value(old(self).text@, old(self).cur(), stop)),
    )]
    fn value(&mut self, stop: bool) -> Read {
        proof! { reveal(g::value); }
        if self.at('(') {
            return self.list_value();
        }
        if self.at('[') || self.at('{') {
            return self.range_value();
        }
        if let Some(end) = self.column_end() {
            let next = scan::run(self.text, end, Class::Blank);
            if scan::on(self.text, next, '(') && !scan::hyphen(self.text, self.pos, end) {
                return self.call(end);
            }
        }
        if stop {
            let end = scan::run(self.text, self.pos, Class::Bare);
            if scan::clause_word(self.text, self.pos, end) {
                return fail_at(
                    "",
                    self.text,
                    self.pos,
                    end,
                    " starts a clause: a value is missing before it",
                );
            }
        }
        self.scalar(false)
    }

    /// A quoted or bare value; after a comparison, a number or a field.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            reads(*old(self), *final(self), r, g::scalar(old(self).text@, old(self).cur(), compared)),
    )]
    fn scalar(&mut self, compared: bool) -> Read {
        proof! { reveal(g::scalar); }
        if self.at_quote() {
            return self.string();
        }
        let start = self.pos;
        let end = scan::run(self.text, start, Class::Bare);
        proof! { lemma_at(self.text@, start, end); }
        if end == start {
            return fail("expected a value", start);
        }
        if scan::operator_word(self.text, start, end) {
            return fail_at(
                "",
                self.text,
                start,
                end,
                " is an operator, not a value: put it in double quotes to search for it",
            );
        }
        if let Some(('@', name)) = scan::next_char(self.text, start) {
            let field = scan::field_end(self.text, name);
            let whole = match field {
                Some(e) => {
                    proof! { lemma_at(self.text@, e, end); }
                    e == end
                }
                None => false,
            };
            if !whole || scan::boolean(self.text, name, end) {
                return fail("`@` takes the name of a field", start);
            }
        } else if compared && !scan::number(self.text, start, end) {
            return fail("a comparison takes a number", start);
        }
        self.bump(K::Word, end);
        Ok(())
    }

    /// `(`, values with a comma between, `)`.
    #[verus_spec(r =>
        requires
            old(self).wf(),
            g::on(old(self).text@, old(self).cur(), '('),
        ensures
            reads(*old(self), *final(self), r, g::items(
                old(self).text@,
                g::after(old(self).text@, old(self).cur() + 1),
            )),
    )]
    fn list_value(&mut self) -> Read {
        proof! { lemma_cur(self.text@, self.pos); }
        self.tree.start(K::List);
        self.expect('(')?;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.onward(*old(self)),
                0 <= old(self).cur(),
            invariant_except_break
                g::items(self.text@, g::after(self.text@, old(self).cur() + 1)) == g::items(self.text@, self.cur()),
            ensures
                self.onward(*old(self)),
                g::items(self.text@, g::after(self.text@, old(self).cur() + 1)) == g::lit(self.text@, self.cur(), ')'),
            decreases self.left(),
        ))]
        loop {
            proof! { lemma_cur(self.text@, self.pos); }
            self.scalar(false)?;
            proof! { lemma_cur(self.text@, self.pos); }
            if !self.eat(',') {
                break;
            }
            proof! { lemma_cur(self.text@, self.pos); }
        }
        self.expect(')')?;
        self.tree.complete(K::List);
        Ok(())
    }

    /// A range `[low TO high]`, or a network `[address/prefix]`.
    #[verus_spec(r =>
        requires
            old(self).settled(),
            g::on(old(self).text@, old(self).cur(), '[') || g::on(
                old(self).text@,
                old(self).cur(),
                '{',
            ),
        ensures
            reads(*old(self), *final(self), r, g::range(old(self).text@, old(self).cur())),
    )]
    fn range_value(&mut self) -> Read {
        proof! { reveal(g::range); }
        self.tree.start(K::Range);
        let Some((open, inside)) = scan::next_char(self.text, self.pos) else {
            return fail("expected a range", self.pos);
        };
        self.bump(punctuation(open), inside);
        let network = if open == '[' {
            scan::cidr(self.text, inside)
        } else {
            None
        };
        if let Some((from, end)) = network {
            proof! {
                lemma_cur(self.text@, inside);
                lemma_cur(self.text@, from);
            }
            self.pos = from;
            self.bump(K::Word, end);
            self.expect(']')?;
            self.tree.complete(K::Range);
            return Ok(());
        }
        self.bound()?;
        self.ws();
        let Some(end) = scan::range_to(self.text, self.pos) else {
            return fail("a range is [low TO high]", self.pos);
        };
        self.bump(K::Keyword, end);
        self.bound()?;
        if !self.eat(']') && !self.eat('}') {
            return fail("a range closes with ] or }", self.pos);
        }
        self.tree.complete(K::Range);
        Ok(())
    }

    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            reads(*old(self), *final(self), r, g::bound(old(self).text@, old(self).cur())),
    )]
    fn bound(&mut self) -> Read {
        if self.at_quote() {
            return self.string();
        }
        self.word_of(Class::Bound, "expected a range bound")
    }

    /// The run of `class` that is the next token; `message` when there is none.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            reads(*old(self), *final(self), r, g::past(
                old(self).text@,
                g::some_run(old(self).text@, old(self).cur(), class),
            )),
    )]
    fn word_of(&mut self, class: Class, message: &str) -> Read {
        self.ws();
        let end = scan::run(self.text, self.pos, class);
        proof! { lemma_at(self.text@, self.pos, end); }
        if end == self.pos {
            return fail(message, self.pos);
        }
        self.bump(K::Word, end);
        Ok(())
    }

    /// A filter function's call: its name up to `name`, then `(` arguments `)`.
    #[verus_spec(r =>
        requires
            old(self).word(name),
        ensures
            reads(*old(self), *final(self), r, g::call(
                old(self).text@,
                g::after(old(self).text@, at(old(self).text@, name)),
            )),
    )]
    fn call(&mut self, name: usize) -> Read {
        proof! {
            reveal(g::call);
            lemma_cur(self.text@, self.pos);
        }
        self.tree.start(K::Call);
        self.bump(K::Word, name);
        self.expect('(')?;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.onward(*old(self)),
                0 <= old(self).cur(),
            invariant_except_break
                g::call(self.text@, g::after(self.text@, at(self.text@, name))) == g::arguments(self.text@, self.cur()),
            ensures
                self.onward(*old(self)),
                g::call(self.text@, g::after(self.text@, at(self.text@, name))) == g::lit(self.text@, self.cur(), ')'),
            decreases self.left(),
        ))]
        loop {
            proof! { lemma_cur(self.text@, self.pos); }
            if self.at(')') {
                break;
            }
            if self.at_end() {
                return fail("unclosed function call", self.pos);
            }
            if self.at_quote() {
                self.string()?;
            } else {
                self.word_of(Class::Bare, "expected a function argument")?;
            }
            proof! { lemma_cur(self.text@, self.pos); }
            if self.eat(',') {
                proof! { lemma_cur(self.text@, self.pos); }
                if self.at(')') {
                    return fail("expected a function argument", self.pos);
                }
            }
        }
        self.expect(')')?;
        self.tree.complete(K::Call);
        Ok(())
    }

    // -- advanced (Search only) -------------------------------------------------

    #[verus_spec(r =>
        requires
            old(self).wf(),
            old(self).depth <= MAX_DEPTH,
        ensures
            reads(*old(self), *final(self), r, g::advanced(old(self).text@, old(self).cur())),
    )]
    fn advanced(&mut self) -> Read {
        proof! { lemma_cur(self.text@, self.pos); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.text == old(self).text,
                self.depth == old(self).depth,
                0 <= old(self).cur() <= self.cur(),
                self.depth <= MAX_DEPTH,
            invariant_except_break
                g::advanced(self.text@, old(self).cur()) == g::advanced(self.text@, self.cur()),
            ensures
                self.onward(*old(self)),
                g::advanced(self.text@, old(self).cur()) == Some(self.cur()),
            decreases self.left(),
        ))]
        loop {
            proof! { lemma_cur(self.text@, self.pos); }
            self.statement()?;
            proof! { lemma_cur(self.text@, self.pos); }
            if !self.eat('|') {
                break;
            }
            proof! { lemma_cur(self.text@, self.pos); }
        }
        Ok(())
    }

    #[verus_spec(r =>
        requires
            old(self).wf(),
            old(self).depth <= MAX_DEPTH,
        ensures
            reads(*old(self), *final(self), r, g::statement(old(self).text@, old(self).cur())),
    )]
    fn statement(&mut self) -> Read {
        proof! {
            reveal(g::statement);
            lemma_words();
        }
        match self.keyword("foreach") {
            Some(end) => self.foreach(end),
            None => self.clauses(),
        }
    }

    /// Whether a statement ends here.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).still(*old(self)),
            r == g::statement_end(final(self).text@, final(self).cur()),
    )]
    fn statement_end(&mut self) -> bool {
        self.at_end() || self.at('|') || self.at(']')
    }

    /// A statement's clauses, in any order: the checks report the order.
    #[verus_spec(r =>
        requires
            old(self).wf(),
            old(self).depth <= MAX_DEPTH,
        ensures
            reads(*old(self), *final(self), r, g::clauses(
                old(self).text@,
                old(self).cur(),
                Last::Nothing,
            )),
    )]
    fn clauses(&mut self) -> Read {
        self.tree.start(K::Statement);
        if self.statement_end() {
            return fail("an empty statement: a pipe joins two statements", self.pos);
        }
        let mut last = Last::Nothing;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.text == old(self).text,
                self.depth == old(self).depth,
                self.depth <= MAX_DEPTH,
                last is Nothing ==> self.cur() == old(self).cur() && !g::statement_end(
                    self.text@,
                    self.cur(),
                ),
                !(last is Nothing) ==> old(self).cur() < self.cur(),
                g::clauses(self.text@, old(self).cur(), Last::Nothing) == g::clauses(
                    self.text@,
                    self.cur(),
                    last,
                ),
            ensures
                self.onward(*old(self)),
                g::clauses(self.text@, old(self).cur(), Last::Nothing) == Some(self.cur()),
            decreases self.left(),
        ))]
        loop {
            proof! { lemma_cur(self.text@, self.pos); }
            if self.statement_end() {
                break;
            }
            self.clause(&mut last)?;
            proof! { lemma_cur(self.text@, self.pos); }
        }
        self.tree.complete(K::Statement);
        Ok(())
    }

    /// One clause, after `last`, which it becomes.
    #[verus_spec(r =>
        requires
            old(self).wf(),
            old(self).depth <= MAX_DEPTH,
        ensures
            r matches Ok(_) ==> final(self).onward(*old(self)) && g::clause(
                old(self).text@,
                old(self).cur(),
                *old(last),
            ) == Some((final(self).cur(), *final(last))) && !(*final(last) is Nothing),
            r matches Err(e) ==> g::clause(old(self).text@, old(self).cur(), *old(last)) is None
                || e.limit,
    )]
    fn clause(&mut self, last: &mut Last) -> Read {
        proof! {
            reveal(g::clause);
            lemma_words();
        }
        let before = *last;
        *last = Last::Other;
        if let Some(end) = self.keyword("select") {
            self.open(K::SelectClause, end);
            self.columns()?;
            self.tree.complete(K::SelectClause);
        } else if let Some(end) = self.keyword("from") {
            *last = Last::From;
            self.open(K::FromClause, end);
            self.alias(K::TableName)?;
            self.tree.complete(K::FromClause);
        } else if let Some(end) = self.keyword("where") {
            self.open(K::WhereClause, end);
            self.filter()?;
            self.tree.complete(K::WhereClause);
        } else if let Some(end) = self.keyword("as") {
            self.open(K::AsClause, end);
            self.alias(K::TableName)?;
            self.tree.complete(K::AsClause);
        } else if let Some(end) = self.keyword("group-by") {
            self.open(K::GroupByClause, end);
            self.names(false)?;
            self.tree.complete(K::GroupByClause);
        } else if let Some(end) = self.keyword("order-by") {
            self.open(K::OrderByClause, end);
            self.names(true)?;
            self.tree.complete(K::OrderByClause);
        } else if let Some(end) = self.keyword("limit") {
            self.open(K::LimitClause, end);
            self.positive()?;
            self.tree.complete(K::LimitClause);
        } else if matches!(before, Last::Other) {
            return fail("expected a clause", self.pos);
        } else {
            // A bare filter is an implicit WHERE.
            self.filter()?;
        }
        Ok(())
    }

    /// Opens a clause of `kind` with its keyword, which ends at `end`.
    #[verus_spec(
        requires
            old(self).settled(),
            boundary(old(self).text@, end),
            at(old(self).text@, end) > old(self).cur(),
        ensures
            final(self).onward(*old(self)),
            final(self).cur() == g::after(old(self).text@, at(old(self).text@, end)),
    )]
    fn open(&mut self, kind: K, end: usize) {
        proof! { lemma_at(self.text@, self.pos, end); }
        self.tree.start(kind);
        self.bump(K::Keyword, end);
    }

    /// A statement's filter.
    #[verus_spec(r =>
        requires
            old(self).wf(),
            old(self).depth <= MAX_DEPTH,
        ensures
            reads(*old(self), *final(self), r, g::filter(old(self).text@, old(self).cur())),
    )]
    fn filter(&mut self) -> Read {
        proof! { reveal(g::filter); }
        self.tree.start(K::Filter);
        self.or_expr(true)?;
        self.tree.complete(K::Filter);
        Ok(())
    }

    /// A positive integer.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            reads(*old(self), *final(self), r, g::positive(old(self).text@, old(self).cur())),
    )]
    fn positive(&mut self) -> Read {
        proof! { reveal(g::positive); }
        self.ws();
        let end = scan::run(self.text, self.pos, Class::Digit);
        proof! { lemma_at(self.text@, self.pos, end); }
        if end == self.pos || scan::zeros(self.text, self.pos, end) {
            return fail("LIMIT takes a positive integer", self.pos);
        }
        self.bump(K::Word, end);
        Ok(())
    }

    /// `FOREACH`, which ends at `end`, a field, a statement in brackets, and a
    /// `LIMIT`.
    #[verus_spec(r =>
        requires
            old(self).settled(),
            old(self).depth <= MAX_DEPTH,
            boundary(old(self).text@, end),
            at(old(self).text@, end) > old(self).cur(),
        ensures
            reads(*old(self), *final(self), r, g::foreach(
                old(self).text@,
                g::after(old(self).text@, at(old(self).text@, end)),
            )),
    )]
    fn foreach(&mut self, end: usize) -> Read {
        proof! {
            reveal(g::foreach);
            lemma_words();
        }
        self.open(K::ForeachStatement, end);
        self.column_name("FOREACH names a field")?;
        self.expect('[')?;
        if self.keyword("foreach").is_some() {
            return fail("a FOREACH sub-query holds no FOREACH", self.pos);
        }
        self.clauses()?;
        self.expect(']')?;
        if let Some(end) = self.keyword("limit") {
            self.open(K::LimitClause, end);
            self.positive()?;
            self.tree.complete(K::LimitClause);
        }
        self.tree.complete(K::ForeachStatement);
        Ok(())
    }

    /// `[ DISTINCT ]` and the columns of `SELECT`.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            reads(*old(self), *final(self), r, g::selection(old(self).text@, old(self).cur())),
    )]
    fn columns(&mut self) -> Read {
        proof! {
            reveal(g::selection);
            lemma_words();
            lemma_cur(self.text@, self.pos);
        }
        let _ = self.take("distinct");
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.text == old(self).text,
                self.depth == old(self).depth,
                0 <= old(self).cur() <= self.cur(),
            invariant_except_break
                g::selection(self.text@, old(self).cur()) == g::columns(self.text@, self.cur()),
            ensures
                self.onward(*old(self)),
                g::selection(self.text@, old(self).cur()) == Some(self.cur()),
            decreases self.left(),
        ))]
        loop {
            proof! { lemma_cur(self.text@, self.pos); }
            self.column()?;
            proof! { lemma_cur(self.text@, self.pos); }
            if !self.eat(',') {
                break;
            }
            proof! { lemma_cur(self.text@, self.pos); }
        }
        Ok(())
    }

    /// `*`, a field or an aggregation, then `AS name`.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            reads(*old(self), *final(self), r, g::column(old(self).text@, old(self).cur())),
    )]
    fn column(&mut self) -> Read {
        proof! {
            reveal(g::column);
            reveal(g::selected);
            lemma_words();
        }
        self.ws();
        self.tree.start(K::Column);
        if !self.eat('*') {
            let Some(end) = self.column_end() else {
                return fail("expected a column", self.pos);
            };
            let next = scan::run(self.text, end, Class::Blank);
            if scan::on(self.text, next, '(') {
                self.select_call(end)?;
            } else {
                self.name(K::FieldName, end);
            }
        }
        if self.take("as") {
            self.alias(K::Alias)?;
        }
        self.tree.complete(K::Column);
        Ok(())
    }

    /// An aggregation or `RGX_EXTRACT`, its name up to `name`.
    #[verus_spec(r =>
        requires
            old(self).word(name),
            g::on(old(self).text@, g::after(old(self).text@, at(old(self).text@, name)), '('),
            g::column_end(old(self).text@, old(self).cur()) == Some(at(old(self).text@, name)),
        ensures
            reads(*old(self), *final(self), r, g::selected(old(self).text@, old(self).cur())),
    )]
    fn select_call(&mut self, name: usize) -> Read {
        proof! {
            reveal(g::selected);
            reveal(g::aggregated);
            lemma_words();
        }
        let extract = scan::is(self.text, self.pos, name, "rgx_extract");
        self.tree.start(K::Aggregate);
        self.bump(K::Word, name);
        self.expect('(')?;
        if extract {
            if !self.at(')') {
                self.extracted()?;
            }
        } else {
            if !self.eat('*') {
                self.column_name("an aggregation takes one field")?;
            }
            if self.at(',') {
                // More than one field: all up to the `)` is passed over, strings
                // or not.
                let end = scan::run(self.text, self.pos, Class::Skipped);
                proof! {
                    lemma_at(self.text@, self.pos, end);
                    lemma_run(self.text@, self.cur(), Class::Skipped);
                }
                self.tree.skipped(self.pos, end);
                self.pos = end;
            }
        }
        self.expect(')')?;
        self.tree.complete(K::Aggregate);
        Ok(())
    }

    /// A name after `AS` or `FROM`, in a node of `kind`.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            reads(*old(self), *final(self), r, g::alias(old(self).text@, old(self).cur())),
    )]
    fn alias(&mut self, kind: K) -> Read {
        proof! { reveal(g::alias); }
        self.ws();
        match scan::name_end(self.text, self.pos) {
            Some(end) => {
                self.name(kind, end);
                Ok(())
            }
            None => fail("expected a name: letters, digits and `_`", self.pos),
        }
    }

    /// The arguments of `RGX_EXTRACT`, up to its `)`: strings and fields.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            r is Ok ==> final(self).onward(*old(self)) && g::extracted(
                old(self).text@,
                old(self).cur(),
            ) == g::lit(final(self).text@, final(self).cur(), ')'),
            r matches Err(e) ==> g::extracted(old(self).text@, old(self).cur()) is None || e.limit,
    )]
    fn extracted(&mut self) -> Read {
        proof! { lemma_cur(self.text@, self.pos); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.text == old(self).text,
                self.depth == old(self).depth,
                0 <= old(self).cur() <= self.cur(),
            invariant_except_break
                g::extracted(self.text@, old(self).cur()) == g::extracted(self.text@, self.cur()),
            ensures
                self.onward(*old(self)),
                g::extracted(self.text@, old(self).cur()) == g::lit(self.text@, self.cur(), ')'),
            decreases self.left(),
        ))]
        loop {
            proof! {
                reveal(g::extracted);
                lemma_cur(self.text@, self.pos);
            }
            if self.at_quote() {
                self.string()?;
            } else {
                self.column_name("expected a field or a pattern")?;
            }
            proof! { lemma_cur(self.text@, self.pos); }
            if !self.eat(',') {
                break;
            }
            proof! { lemma_cur(self.text@, self.pos); }
        }
        Ok(())
    }

    /// Fields with a comma between; `ordered`, each with its `ASC` or `DESC`.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            reads(*old(self), *final(self), r, g::names(old(self).text@, old(self).cur(), ordered)),
    )]
    fn names(&mut self, ordered: bool) -> Read {
        proof! { lemma_cur(self.text@, self.pos); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.text == old(self).text,
                self.depth == old(self).depth,
                0 <= old(self).cur() <= self.cur(),
            invariant_except_break
                g::names(self.text@, old(self).cur(), ordered) == g::names(self.text@, self.cur(), ordered),
            ensures
                self.onward(*old(self)),
                g::names(self.text@, old(self).cur(), ordered) == Some(self.cur()),
            decreases self.left(),
        ))]
        loop {
            proof! {
                reveal(g::names);
                lemma_words();
                lemma_cur(self.text@, self.pos);
            }
            self.column_name("expected a column")?;
            proof! { lemma_cur(self.text@, self.pos); }
            if ordered && !self.take("asc") {
                let _ = self.take("desc");
            }
            proof! { lemma_cur(self.text@, self.pos); }
            if !self.eat(',') {
                break;
            }
            proof! { lemma_cur(self.text@, self.pos); }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What the proof takes on trust: an error names a limit exactly when the
    /// nesting is what is refused.
    #[test]
    fn only_the_nesting_error_names_a_limit() {
        let error = |text: &str| parse(text).error.map(|e| (e.limit, e.pos, e.message));
        let deep = "(".repeat(MAX_DEPTH + 1);
        let (limit, pos, message) = error(&deep).unwrap();
        assert!(limit, "{message}");
        assert_eq!(pos, MAX_DEPTH);
        for (text, pos, message) in [
            ("a:\"b\" AND", 9, "expected a term"),
            ("(a", 2, "expected `)`"),
            ("a:\"b", 2, "unterminated string"),
            ("a b)", 3, "unexpected `)`"),
            (
                "OR a",
                0,
                "`OR` is an operator, not a term: an operand is missing",
            ),
        ] {
            assert_eq!(
                error(text),
                Some((false, pos, message.to_owned())),
                "{text:?}"
            );
        }
        assert_eq!(error("a:\"b\""), None);
    }
}
