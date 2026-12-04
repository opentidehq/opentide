//! The token source: [`lex`] over a logos lexer, and the [`Input`] the
//! parser reads.

use crate::TokenSet;
use rowan::{SyntaxKind, TextRange, TextSize};
use vstd::prelude::*;

/// The kinds a language gives the toolkit.
#[derive(Clone, Copy, Debug)]
pub struct Grammar {
    /// What [`Parser::current`](crate::Parser::current) returns past the
    /// last token.
    pub eof: SyntaxKind,
    /// The node that wraps unexpected tokens.
    pub error: SyntaxKind,
    /// Whitespace and comments: in the tree, never seen by the grammar.
    pub trivia: TokenSet,
    /// The deepest nesting [`Parser::enter`](crate::Parser::enter) allows;
    /// past it the rest of the input is one error node and one diagnostic,
    /// never a stack overflow. A language sets it at or above the depth its
    /// `deep_queries` floor requires (what its tree-sitter engine accepted).
    pub max_depth: u32,
}

/// One token of the source.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lexeme {
    /// What the lexer made of it: its token kind.
    pub kind: SyntaxKind,
    /// Its byte range in the source.
    pub range: TextRange,
}

/// Lexes `source` with the logos token `T`; `kind` maps each token (or
/// logos's error) and its text to a kind.
///
/// Every byte ends up in one lexeme, so `T` must not `skip` anything:
/// whitespace and comments are tokens (trivia). An error is one character,
/// and lexing resumes after it with a fresh lexer (as tree-sitter's lexer
/// skips a character): logos does not backtrack, so its error span would
/// swallow a valid prefix of what follows. A language with lexer modes
/// (`morph`, or a sub-lexer for strings) drives logos itself and builds the
/// lexemes the same way.
pub fn lex<'s, T>(
    source: &'s str,
    mut kind: impl FnMut(Result<T, T::Error>, &'s str) -> SyntaxKind,
) -> Vec<Lexeme>
where
    T: logos::Logos<'s, Source = str>,
    T::Extras: Default,
{
    let mut out = Vec::new();
    let mut base = 0;
    'restart: while base < source.len() {
        // `base` is 0 or an error's end, which `ceil_char_boundary` puts on a
        // char boundary; one that is not fails here and lexes nothing more.
        let rest = source.get(base..);
        debug_assert!(rest.is_some(), "{base} in {} bytes", source.len());
        let mut lexer = T::lexer(rest.unwrap_or_default());
        while let Some(token) = lexer.next() {
            let span = lexer.span();
            let start = base + span.start;
            let error = token.is_err();
            let end = if error {
                // One character: the next character boundary after `start`.
                source.ceil_char_boundary(start + 1)
            } else {
                base + span.end
            };
            debug_assert!(
                out.last()
                    .is_none_or(|l: &Lexeme| l.range.end() == offset(start)),
                "the lexer skipped bytes before {start}: a lossless lexer has no `skip`"
            );
            out.push(Lexeme {
                kind: kind(token, source.get(start..end).unwrap_or("")),
                range: range(start, end),
            });
            if error {
                base = end;
                continue 'restart;
            }
        }
        break;
    }
    out
}

/// A byte offset as a [`TextSize`]; rowan's sizes are `u32`, and a source
/// past 4 GiB is clamped rather than wrapped.
pub(crate) fn offset(n: usize) -> TextSize {
    TextSize::from(u32::try_from(n).unwrap_or(u32::MAX))
}

/// `start..end` as a [`TextRange`], never inverted.
pub(crate) fn range(start: usize, end: usize) -> TextRange {
    TextRange::new(offset(start), offset(end.max(start)))
}

/// Whether `lexemes` tile `source` ([`Input::new`]).
fn tiles(source: &str, lexemes: &[Lexeme]) -> bool {
    let mut end = 0usize;
    for l in lexemes {
        let (start, stop) = (usize::from(l.range.start()), usize::from(l.range.end()));
        if start != end || !source.is_char_boundary(stop) {
            return false;
        }
        end = stop;
    }
    end == source.len()
}

/// A source and its lexemes, with the significant ones (not trivia) indexed
/// for the parser's lookahead.
#[derive(Debug)]
pub struct Input<'s> {
    pub(crate) source: &'s str,
    pub(crate) lexemes: Vec<Lexeme>,
    pub(crate) significant: Vec<usize>,
    pub(crate) grammar: Grammar,
}

verus! {

// rowan's text offsets, opaque: the proofs only carry them to the errors.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTextSize(TextSize);

// The input is opaque to the proofs: they read it through the accessors
// below, trusted (docs/internal/proofs.md).
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExInput<'s>(Input<'s>);

// A lexeme, opaque: the proofs read only the span `push_lexeme` gave it.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExLexeme(Lexeme);

/// How many lexemes `input` has. Trusted, with [`lexeme_text`]: what
/// `Input::len` and `Input::text_at` read (docs/internal/proofs.md).
pub uninterp spec fn lexeme_count(input: Input<'_>) -> nat;

/// The text of `input`'s lexeme `i`, as [`Input::text_at`] reads it.
pub uninterp spec fn lexeme_text(input: Input<'_>, i: int) -> Seq<char>;

/// The texts of `input`'s first `n` lexemes, in order: with `n` the count,
/// the source, when the lexemes tile it ([`Input::new`]).
pub open spec fn lexeme_texts(input: Input<'_>, n: nat) -> Seq<char>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        lexeme_texts(input, (n - 1) as nat) + lexeme_text(input, n - 1)
    }
}

impl<'s> Input<'s> {
    /// How many lexemes there are.
    #[verifier::external_body]
    pub(crate) fn len(&self) -> (r: usize)
        ensures
            r == lexeme_count(*self),
    {
        self.lexemes.len()
    }

    /// The text of lexeme `i`: always the same text for one lexeme.
    #[verifier::external_body]
    pub(crate) fn text_at(&self, i: usize) -> (r: &'s str)
        ensures
            r@ == lexeme_text(*self, i as int),
    {
        self.lexemes.get(i).map_or("", |l| self.text(l))
    }

    /// The kind of lexeme `i` (the error kind past the last).
    #[verifier::external_body]
    pub(crate) fn kind_at(&self, i: usize) -> SyntaxKind {
        self.lexemes.get(i).map_or(self.grammar.error, |l| l.kind)
    }

    /// Lexeme `i`'s kind and text, when it is trivia (`None` past the last).
    #[verifier::external_body]
    pub(crate) fn trivia(&self, i: usize) -> (r: Option<(SyntaxKind, &'s str)>)
        ensures
            r is Some ==> i < lexeme_count(*self) && r->Some_0.1@ == lexeme_text(*self, i as int),
            lexeme_count(*self) <= usize::MAX,
    {
        let l = self.lexemes.get(i)?;
        self.grammar.trivia.contains(l.kind).then(|| (l.kind, self.text(l)))
    }

    /// Lexeme `i`'s text and where it ends, when there is one.
    #[verifier::external_body]
    pub(crate) fn token_at(&self, i: usize) -> (r: Option<(&'s str, TextSize)>)
        ensures
            (r is Some) == (i < lexeme_count(*self)),
            r is Some ==> r->Some_0.0@ == lexeme_text(*self, i as int),
            lexeme_count(*self) <= usize::MAX,
    {
        self.lexemes.get(i).map(|l| (self.text(l), l.range.end()))
    }

    /// The kind of the node that wraps unexpected tokens.
    #[verifier::external_body]
    pub(crate) fn error_kind(&self) -> SyntaxKind {
        self.grammar.error
    }
}

} // verus!

impl<'s> Input<'s> {
    /// The input of `source`'s `lexemes`, which must tile it: in source
    /// order, contiguous, from 0 to `source.len()`, on char boundaries.
    /// Debug builds check it; a release build given lexemes that do not tile
    /// the source builds a tree that misses bytes.
    pub fn new(source: &'s str, lexemes: Vec<Lexeme>, grammar: Grammar) -> Self {
        debug_assert!(
            tiles(source, &lexemes),
            "the lexemes do not tile the source (in order, contiguous, 0 to its length, on char boundaries)"
        );
        let significant = (0..lexemes.len())
            .filter(|&i| !grammar.trivia.contains(lexemes[i].kind))
            .collect();
        Self {
            source,
            lexemes,
            significant,
            grammar,
        }
    }

    /// The source text.
    pub fn source(&self) -> &'s str {
        self.source
    }

    /// Every lexeme, trivia included.
    pub fn lexemes(&self) -> &[Lexeme] {
        &self.lexemes
    }

    /// The grammar's kinds.
    pub fn grammar(&self) -> Grammar {
        self.grammar
    }

    /// The text of `lexeme`.
    pub(crate) fn text(&self, lexeme: &Lexeme) -> &'s str {
        self.source
            .get(std::ops::Range::<usize>::from(lexeme.range))
            .unwrap_or("")
    }

    /// The `n`th significant lexeme.
    pub(crate) fn significant(&self, n: usize) -> Option<&Lexeme> {
        self.significant.get(n).and_then(|&i| self.lexemes.get(i))
    }
}
