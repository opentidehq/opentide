//! The token source: [`lex`] over a logos lexer, and the [`Input`] the
//! parser reads.

use crate::{TokenKind, TokenSet};
use rowan::{SyntaxKind, TextRange, TextSize};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_start_end_of_seq};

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

// logos, outside Verus: `StrToken`'s one impl, for every logos token over a
// `str` source. `logos::Logos` cannot be declared to Verus (its `Source`
// bound has a generic associated type, `Slice<'a>`, which stops the
// verifier), so `lex` is generic over `StrToken`, declared below, and this
// impl is where logos is reached: trusted, docs/internal/proofs.md.
impl<'s, T> sealed::Sealed<'s> for T
where
    T: logos::Logos<'s, Source = str>,
    T::Extras: Default,
{
}

impl<'s, T> StrToken<'s> for T
where
    T: logos::Logos<'s, Source = str>,
    T::Extras: Default,
{
    type Error = T::Error;
    type Lexer = logos::Lexer<'s, T>;

    fn start(source: &'s str) -> Self::Lexer {
        T::lexer(source)
    }

    fn next(lexer: &mut Self::Lexer) -> Option<Result<Self, Self::Error>> {
        lexer.next()
    }

    fn end(lexer: &Self::Lexer) -> usize {
        lexer.span().end
    }

    fn resume(lexer: &mut Self::Lexer, source: &'s str, at: usize) {
        let extras = std::mem::take(&mut lexer.extras);
        *lexer = T::lexer_with_extras(source, extras);
        lexer.bump(at);
    }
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
fn lexemes_tile(source: &str, lexemes: &[Lexeme]) -> bool {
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

/// The seal on [`StrToken`]: only logos tokens implement it.
mod sealed;

#[verus_verify]
impl<'s> Input<'s> {
    /// How many lexemes there are.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r == lexeme_count(*self))]
    pub(crate) fn len(&self) -> usize {
        self.lexemes.len()
    }

    /// The text of lexeme `i`: always the same text for one lexeme.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r@ == lexeme_text(*self, i as int))]
    pub(crate) fn text_at(&self, i: usize) -> &'s str {
        self.lexemes.get(i).map_or("", |l| self.text(l))
    }

    /// The kind [`Parser::nth`](crate::Parser::nth) gives past the last token.
    #[inline]
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r == eof_of(*self))]
    pub(crate) fn eof(&self) -> SyntaxKind {
        self.grammar.eof
    }

    /// The deepest nesting the grammar allows.
    #[inline]
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r == max_depth_of(*self))]
    pub(crate) fn max_depth(&self) -> u32 {
        self.grammar.max_depth
    }

    /// How many significant tokens there are.
    #[inline]
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r == tokens_of(*self).len())]
    pub(crate) fn token_count(&self) -> usize {
        self.significant.len()
    }

    /// The kind of the `n`th significant token after `pos`, or the end's.
    ///
    /// The sum cannot overflow: `pos` counts a `Vec`'s elements of 4 bytes or
    /// more, and `n` is small or goes no further than they do. So in the two functions below.
    #[inline]
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            pos <= tokens_of(*self).len(),
            n <= 0xffff || pos + n <= tokens_of(*self).len(),
        ensures
            r == kind_in(tokens_of(*self), eof_of(*self), pos + n),
    )]
    pub(crate) fn kind_after(&self, pos: usize, n: usize) -> SyntaxKind {
        self.significant(pos + n)
            .map_or(self.grammar.eof, |l| l.kind)
    }

    /// The text of the `n`th significant token after `pos` (`""` past the
    /// last).
    #[inline]
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            pos <= tokens_of(*self).len(),
            n <= 0xffff || pos + n <= tokens_of(*self).len(),
        ensures
            r@ == text_in(tokens_of(*self), pos + n),
    )]
    pub(crate) fn text_after(&self, pos: usize, n: usize) -> &'s str {
        self.significant(pos + n).map_or("", |l| self.text(l))
    }

    /// Where the `n`th significant token after `pos` is.
    #[inline]
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            pos <= tokens_of(*self).len(),
            n <= 0xffff || pos + n <= tokens_of(*self).len(),
        ensures
            r == range_in(tokens_of(*self), pos + n),
    )]
    pub(crate) fn range_after(&self, pos: usize, n: usize) -> Option<TextRange> {
        self.significant(pos + n).map(|l| l.range)
    }

    /// Whether the `n`th significant token after `pos` ends where the one after
    /// it starts; `false` when there are not two.
    #[inline]
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            pos <= tokens_of(*self).len(),
            n < 0xffff,
        ensures
            r == touching(tokens_of(*self), pos + n),
    )]
    pub(crate) fn touching_after(&self, pos: usize, n: usize) -> bool {
        match (self.significant(pos + n), self.significant(pos + n + 1)) {
            (Some(a), Some(b)) => a.range.end() == b.range.start(),
            _ => false,
        }
    }

    /// The kind of lexeme `i` (the error kind past the last).
    #[verus_verify(external_body)]
    pub(crate) fn kind_at(&self, i: usize) -> SyntaxKind {
        self.lexemes.get(i).map_or(self.grammar.error, |l| l.kind)
    }

    /// Lexeme `i`'s kind and text, when it is trivia (`None` past the last).
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r is Some ==> i < lexeme_count(*self) && r->Some_0.1@ == lexeme_text(*self, i as int),
            lexeme_count(*self) <= usize::MAX,
    )]
    pub(crate) fn trivia(&self, i: usize) -> Option<(SyntaxKind, &'s str)> {
        let l = self.lexemes.get(i)?;
        self.grammar
            .trivia
            .contains(l.kind)
            .then(|| (l.kind, self.text(l)))
    }

    /// Lexeme `i`'s text and where it ends, when there is one.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            (r is Some) == (i < lexeme_count(*self)),
            r is Some ==> r->Some_0.0@ == lexeme_text(*self, i as int),
            lexeme_count(*self) <= usize::MAX,
    )]
    pub(crate) fn token_at(&self, i: usize) -> Option<(&'s str, TextSize)> {
        self.lexemes.get(i).map(|l| (self.text(l), l.range.end()))
    }

    /// The kind of the node that wraps unexpected tokens.
    #[verus_verify(external_body)]
    pub(crate) fn error_kind(&self) -> SyntaxKind {
        self.grammar.error
    }
}

/// Pushes a lexeme of `kind` over `start..end` of the source. Trusted:
/// rowan's `TextRange` is outside the proof (docs/internal/proofs.md). Every
/// proved lexer pushes its lexemes through it.
#[verus_verify(external_body)]
#[verus_spec(
    ensures
        final(out)@.len() == old(out)@.len() + 1,
        final(out)@.drop_last() == old(out)@,
        lexeme_span(final(out)@.last()) == (start as int, end as int),
        lexeme_kind(final(out)@.last()) == kind,
)]
pub fn push_lexeme(out: &mut Vec<Lexeme>, kind: SyntaxKind, start: usize, end: usize) {
    out.push(Lexeme {
        kind,
        range: range(start, end),
    });
}

/// The span of `l`, as `lexeme_span` reads it: rowan's `TextRange` read back
/// as offsets. Trusted, with `push_lexeme` (docs/internal/proofs.md): the one
/// read of a lexeme's span every proved lexer can share.
#[verus_verify(external_body)]
#[verus_spec(r => ensures (r.0 as int, r.1 as int) == lexeme_span(*l))]
pub fn lexeme_bounds(l: &Lexeme) -> (usize, usize) {
    (usize::from(l.range.start()), usize::from(l.range.end()))
}

/// `l` itself. Trusted, with `lexeme_bounds`: a `Lexeme` is `Copy`, which
/// Verus does not see through rowan's `TextRange`; the one copy every proved
/// lexer can share.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == *l)]
pub fn lexeme_copy(l: &Lexeme) -> Lexeme {
    *l
}

/// The length of `s` in bytes.
#[expect(
    clippy::needless_as_bytes,
    reason = "Verus bounds a slice's length, not a str's"
)]
#[verus_spec(r => ensures r == s.spec_bytes().len())]
fn text_len(s: &str) -> usize {
    s.as_bytes().len()
}

/// The first char boundary after `start`: where one character from `start`
/// ends (`str::ceil_char_boundary(start + 1)`).
#[verus_spec(end =>
    requires
        start < s.spec_bytes().len(),
    ensures
        start < end <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), end as int),
)]
fn next_boundary(s: &str, start: usize) -> usize {
    let n = text_len(s);
    proof! {
        encode_utf8_valid_utf8(s@);
        is_char_boundary_start_end_of_seq(s.spec_bytes());
    }
    let mut end = start + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == s.spec_bytes().len(),
            start < end <= n,
            is_char_boundary(s.spec_bytes(), n as int),
        decreases n - end,
    ))]
    while end < n && !s.is_char_boundary(end) {
        end += 1;
    }
    end
}

/// `lex`'s loop over `tokens`, a lexer of `source` at its start: each token
/// becomes a lexeme from where the last ended, an error one character, after
/// which the lexer resumes. The lexemes tile the source, whatever the lexer
/// returns within what it promises (`TokenStream`).
#[verus_spec(r =>
    requires
        stream_text(*old(tokens)) == source.spec_bytes(),
        stream_at(*old(tokens)) == 0,
    ensures
        tiled(r@, source.spec_bytes()),
)]
pub fn lex_tokens<S: TokenStream>(source: &str, tokens: &mut S) -> Vec<Lexeme> {
    proof! {
        encode_utf8_valid_utf8(source@);
        is_char_boundary_start_end_of_seq(source.spec_bytes());
        assert(Seq::<Lexeme>::empty().map_values(|l: Lexeme| lexeme_span(l)) =~= Seq::empty());
    }
    lex_from(source, tokens, Vec::new(), 0)
}

/// [`lex_tokens`]'s loop from `pos`, where `out`, the lexemes so far, end
/// and `tokens` is.
#[expect(
    clippy::while_let_loop,
    reason = "Verus states the loop's exit (`ensures`) on a `loop`"
)]
#[verus_spec(r =>
    requires
        stream_text(*old(tokens)) == source.spec_bytes(),
        stream_at(*old(tokens)) == pos,
        pos <= source.spec_bytes().len(),
        is_char_boundary(source.spec_bytes(), pos as int),
        tiles(out@.map_values(|l: Lexeme| lexeme_span(l)), source.spec_bytes(), pos as int),
    ensures
        tiled(r@, source.spec_bytes()),
)]
fn lex_from<S: TokenStream>(
    source: &str,
    tokens: &mut S,
    out: Vec<Lexeme>,
    pos: usize,
) -> Vec<Lexeme> {
    proof_decl! { let ghost n = source.spec_bytes().len(); }
    let mut out = out;
    let mut pos = pos;
    proof_decl! { let ghost mut spans: Seq<(int, int)> = out@.map_values(|l: Lexeme| lexeme_span(l)); }
    proof! {
        encode_utf8_valid_utf8(source@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == source.spec_bytes().len(),
            stream_text(*tokens) == source.spec_bytes(),
            pos <= n,
            is_char_boundary(source.spec_bytes(), pos as int),
            out@.len() == spans.len(),
            forall|k: int| 0 <= k < spans.len() ==> lexeme_span(#[trigger] out@[k]) == spans[k],
            tiles(spans, source.spec_bytes(), pos as int),
        invariant_except_break
            stream_at(*tokens) == pos,
        ensures
            pos == n,
        decreases n - pos,
    ))]
    loop {
        let Some((error, logos_end)) = tokens.next_token() else {
            break;
        };
        let end = if error {
            next_boundary(source, pos)
        } else {
            logos_end
        };
        let kind = tokens.kind(pos, end);
        proof_decl! { let ghost before = out@; }
        push_lexeme(&mut out, kind, pos, end);
        proof! {
            lemma_tiles_push(spans, source.spec_bytes(), pos as int, end as int);
            spans = spans.push((pos as int, end as int));
            assert forall|k: int| 0 <= k < spans.len() implies lexeme_span(#[trigger] out@[k])
                == spans[k] by {
                if k < before.len() {
                    assert(out@[k] == before[k]);
                }
            }
        }
        if error && logos_end != end {
            // Resume after the character, with what the callbacks remember.
            tokens.resume(end);
        }
        pos = end;
    }
    proof! {
        assert(out@.map_values(|l: Lexeme| lexeme_span(l)) =~= spans);
    }
    out
}

/// The length of the byte order mark `source` starts with (U+FEFF, three
/// bytes in UTF-8), or 0: a char boundary either way.
#[verus_spec(r =>
    ensures
        r <= source.spec_bytes().len(),
        is_char_boundary(source.spec_bytes(), r as int),
)]
fn bom_len(source: &str) -> usize {
    let b = source.as_bytes();
    proof! {
        encode_utf8_valid_utf8(source@);
    }
    if b.len() >= 3 && b[0] == 0xEF && b[1] == 0xBB && b[2] == 0xBF && source.is_char_boundary(3) {
        3
    } else {
        0
    }
}

/// Gives lexeme `i` of `lexemes` the kind `kind`: its span, and every other
/// lexeme, unchanged. Trusted, with `push_lexeme`: it writes the kind alone
/// (docs/internal/proofs.md).
#[verus_verify(external_body)]
#[expect(
    clippy::ptr_arg,
    reason = "the callers' lexemes are a `Vec`, whose view Verus specifies"
)]
#[verus_spec(
    requires
        i < old(lexemes)@.len(),
    ensures
        final(lexemes)@.len() == old(lexemes)@.len(),
        forall|k: int|
            0 <= k < old(lexemes)@.len() ==> lexeme_span(#[trigger] final(lexemes)@[k])
                == lexeme_span(old(lexemes)@[k]),
        forall|k: int|
            0 <= k < old(lexemes)@.len() ==> lexeme_kind(#[trigger] final(lexemes)@[k]) == (if k
                == i { kind } else { lexeme_kind(old(lexemes)@[k]) }),
)]
pub fn set_kind(lexemes: &mut Vec<Lexeme>, i: usize, kind: SyntaxKind) {
    if let Some(l) = lexemes.get_mut(i) {
        l.kind = kind;
    }
}

/// A logos lexer and the function that names its tokens, as [`lex_tokens`]
/// reads them ([`TokenStream`]): trusted, docs/internal/proofs.md.
#[verus_verify(external_body, reject_recursive_types(T), reject_recursive_types(F))]
pub(crate) struct LogosTokens<'s, T: StrToken<'s>, F> {
    source: &'s str,
    lexer: T::Lexer,
    /// The token `next_token` read last, for `kind`.
    token: Option<Result<T, T::Error>>,
    kind: F,
}

/// The token source of a logos lexer of `source`, at its start, whose tokens
/// `kind` names. Trusted, with `TokenStream`'s contract
/// (docs/internal/proofs.md).
#[verus_verify(external_body)]
#[verus_spec(r => ensures stream_text(r) == source.spec_bytes(), stream_at(r) == 0)]
fn logos_tokens<'s, T, F>(source: &'s str, kind: F) -> LogosTokens<'s, T, F>
where
    T: StrToken<'s>,
    F: FnMut(Result<T, T::Error>, &'s str) -> SyntaxKind,
{
    LogosTokens {
        source,
        lexer: T::start(source),
        token: None,
        kind,
    }
}

#[verus_verify]
impl<'s, T, F> TokenStream for LogosTokens<'s, T, F>
where
    T: StrToken<'s>,
    F: FnMut(Result<T, T::Error>, &'s str) -> SyntaxKind,
{
    #[verus_verify(external_body)]
    fn next_token(&mut self) -> Option<(bool, usize)> {
        let token = T::next(&mut self.lexer)?;
        let error = token.is_err();
        self.token = Some(token);
        Some((error, T::end(&self.lexer)))
    }

    #[verus_verify(external_body)]
    fn resume(&mut self, at: usize) {
        T::resume(&mut self.lexer, self.source, at);
    }

    #[verus_verify(external_body)]
    fn kind(&mut self, start: usize, end: usize) -> SyntaxKind {
        let text = self.source.get(start..end).unwrap_or("");
        match self.token.take() {
            Some(token) => (self.kind)(token, text),
            // Not reached: `lex_tokens` names each token once, after reading it.
            None => SyntaxKind(0),
        }
    }
}

/// Lexes `source` with the logos token `T`; `kind` maps each token (or
/// logos's error) and its text to a kind.
///
/// Every byte ends up in one lexeme, so `T` must not `skip` anything:
/// whitespace and comments are tokens (trivia). An error is one character,
/// and lexing resumes after it (as tree-sitter's lexer skips a character):
/// logos does not backtrack, so its error span would swallow a valid prefix
/// of what follows. The lexer resumes over the same source with the same
/// `extras`, so what a language's callbacks remember (a memo of scans that
/// failed) outlives the error (#2639). A language with lexer modes (`morph`,
/// or a sub-lexer for strings) drives logos itself and builds the lexemes the
/// same way.
///
/// Proved: the lexemes tile the source (`tiled`), whatever the lexer returns
/// within what logos promises (`LogosTokens`, trusted).
#[verus_spec(r => ensures tiled(r@, source.spec_bytes()))]
pub fn lex<'s, T: StrToken<'s>>(
    source: &'s str,
    kind: impl FnMut(Result<T, T::Error>, &'s str) -> SyntaxKind,
) -> Vec<Lexeme> {
    let mut tokens = logos_tokens::<T, _>(source, kind);
    lex_tokens(source, &mut tokens)
}

/// [`lex`], where a byte order mark at the start of `source` is one lexeme
/// of `bom` and the lexer starts after it, over the same source: the offsets
/// stay absolute, as after an error. Proved: the lexemes tile the source.
#[verus_spec(r => ensures tiled(r@, source.spec_bytes()))]
pub fn lex_bom<'s, T: StrToken<'s>>(
    source: &'s str,
    bom: SyntaxKind,
    kind: impl FnMut(Result<T, T::Error>, &'s str) -> SyntaxKind,
) -> Vec<Lexeme> {
    let mut tokens = logos_tokens::<T, _>(source, kind);
    let mut out = Vec::new();
    let at = bom_len(source);
    proof! {
        encode_utf8_valid_utf8(source@);
        is_char_boundary_start_end_of_seq(source.spec_bytes());
        assert(out@.map_values(|l: Lexeme| lexeme_span(l)) =~= Seq::empty());
    }
    if at > 0 {
        push_lexeme(&mut out, bom, 0, at);
        tokens.resume(at);
        proof! {
            lemma_tiles_push(Seq::empty(), source.spec_bytes(), 0, at as int);
            assert(out@.map_values(|l: Lexeme| lexeme_span(l)) =~= seq![(0int, at as int)]);
            assert(Seq::<(int, int)>::empty().push((0int, at as int)) =~= seq![(0int, at as int)]);
        };
    }
    lex_from(source, &mut tokens, out, at)
}

#[verus_verify]
impl<'s> Input<'s> {
    /// The input of `source`'s `lexemes`, which must tile it (`tiled`): in
    /// source order, contiguous, from 0 to `source.len()`, each non-empty and
    /// on a char boundary. A precondition Verus proves at every verified
    /// caller: every parser's `input` (docs/internal/proofs.md). Tests call
    /// it outside the proofs: debug builds check the tiling, and a release
    /// build given lexemes that do not tile the source builds a tree that
    /// misses bytes.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            tiled(lexemes@, source.spec_bytes()),
        ensures
            tokens_of(r) == tokens_in(source@, lexemes@, unread(grammar)),
            eof_of(r) == grammar.eof,
            max_depth_of(r) == grammar.max_depth,
    )]
    pub fn new(source: &'s str, lexemes: Vec<Lexeme>, grammar: Grammar) -> Self {
        debug_assert!(
            lexemes_tile(source, &lexemes),
            "the lexemes do not tile the source (in order, contiguous, 0 to its length, on char boundaries)"
        );
        // A lexeme of the end's kind is no token: past it a grammar would see the end where
        // there is more. No lexer cuts one, and here none need promise it.
        let mut grammar = grammar;
        if let Some(eof) = TokenKind::new(grammar.eof) {
            grammar.trivia = grammar.trivia.with(eof);
        }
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
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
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

/// How many lexemes `input` has. Trusted, with [`lexeme_text`]: what
/// `Input::len` and `Input::text_at` read (docs/internal/proofs.md).
pub uninterp spec fn lexeme_count(input: Input<'_>) -> nat;

/// The text of `input`'s lexeme `i`, as [`Input::text_at`] reads it.
pub uninterp spec fn lexeme_text(input: Input<'_>, i: int) -> Seq<char>;

/// A significant token (not trivia), as a grammar reads it.
#[cfg(verus_keep_ghost)]
pub ghost struct Tok {
    /// Its kind.
    pub kind: SyntaxKind,
    /// Its text.
    pub text: Seq<char>,
    /// Where it is.
    pub range: TextRange,
}

/// `l` as a token of `source`. Trusted: a lexeme is opaque, so its kind is
/// what [`push_lexeme`] and [`set_kind`] give it, and its text and place are
/// not modelled.
pub uninterp spec fn token_in(source: Seq<char>, l: Lexeme) -> Tok;

/// The kind of `l`. Trusted, as [`lexeme_span`].
pub uninterp spec fn lexeme_kind(l: Lexeme) -> SyntaxKind;

/// The kinds `grammar` never reads: its trivia, and the end's own kind when a
/// [`TokenSet`] holds it (every language's: a unit test of each).
pub open spec fn unread(grammar: Grammar) -> ISet<u16> {
    if grammar.eof.0 < 512 {
        grammar.trivia@.insert(grammar.eof.0)
    } else {
        grammar.trivia@
    }
}

/// No token has a kind that `trivia` holds.
pub proof fn lemma_tokens_in(source: Seq<char>, lexemes: Seq<Lexeme>, trivia: ISet<u16>)
    ensures
        forall|i: int|
            0 <= i < tokens_in(source, lexemes, trivia).len() ==> !trivia.contains(
                (#[trigger] tokens_in(source, lexemes, trivia)[i]).kind.0,
            ),
{
    broadcast use vstd::seq_lib::group_filter_ensures;

    let read = |l: Lexeme| !trivia.contains(lexeme_kind(l).0);
    assert forall|i: int|
        0 <= i < tokens_in(source, lexemes, trivia).len() implies !trivia.contains(
        (#[trigger] tokens_in(source, lexemes, trivia)[i]).kind.0,
    ) by {
        assert(read(lexemes.filter(read)[i]));
    }
}

/// The significant tokens of `source`'s `lexemes`: those of no `trivia` kind.
pub open spec fn tokens_in(source: Seq<char>, lexemes: Seq<Lexeme>, trivia: ISet<u16>) -> Seq<Tok> {
    lexemes.filter(|l: Lexeme| !trivia.contains(lexeme_kind(l).0)).map_values(
        |l: Lexeme| Tok { kind: lexeme_kind(l), ..token_in(source, l) },
    )
}

/// The significant tokens of `input`, in order. Trusted, with [`eof_of`] and
/// [`max_depth_of`]: what the parser's accessors read, and what
/// [`Input::new`] makes of the lexemes (docs/internal/proofs.md).
pub uninterp spec fn tokens_of(input: Input<'_>) -> Seq<Tok>;

/// The kind `input`'s grammar gives the end.
pub uninterp spec fn eof_of(input: Input<'_>) -> SyntaxKind;

/// The deepest nesting `input`'s grammar allows.
pub uninterp spec fn max_depth_of(input: Input<'_>) -> u32;

/// The kind of token `i` of `toks`: `eof` past the last.
pub open spec fn kind_in(toks: Seq<Tok>, eof: SyntaxKind, i: int) -> SyntaxKind {
    if 0 <= i < toks.len() {
        toks[i].kind
    } else {
        eof
    }
}

/// The text of token `i` of `toks`: empty past the last.
pub open spec fn text_in(toks: Seq<Tok>, i: int) -> Seq<char> {
    if 0 <= i < toks.len() {
        toks[i].text
    } else {
        Seq::empty()
    }
}

/// Where token `i` of `toks` is.
pub open spec fn range_in(toks: Seq<Tok>, i: int) -> Option<TextRange> {
    if 0 <= i < toks.len() {
        Some(toks[i].range)
    } else {
        None
    }
}

/// Whether one place ends where another starts. Trusted, as [`token_in`]: a
/// `TextRange` is opaque.
pub uninterp spec fn meets(a: TextRange, b: TextRange) -> bool;

/// Whether nothing is between tokens `i` and `i + 1` of `toks`.
pub open spec fn touching(toks: Seq<Tok>, i: int) -> bool {
    0 <= i && i + 1 < toks.len() && meets(toks[i].range, toks[i + 1].range)
}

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

// `lex`'s loop, proved (#2639): whatever a logos lexer returns within what
// it promises (`TokenStream`), the lexemes tile the source.
/// The source bytes of the token source `s`, as [`lex_tokens`] reads it.
/// Uninterpreted: the proof holds for every meaning, and the logos adapter
/// is trusted to mean the source it lexes (docs/internal/proofs.md).
pub uninterp spec fn stream_text<S>(s: S) -> Seq<u8>;

/// Where the next token of the token source `s` starts: the end of the last
/// one, as logos starts each token where the last ended.
pub uninterp spec fn stream_at<S>(s: S) -> int;

/// A token source as [`lex_tokens`] reads it: what logos promises of its
/// lexer, trusted (docs/internal/proofs.md).
pub trait TokenStream: Sized {
    /// The next token: whether it is an error, and where logos ended it.
    /// None exactly at the end of the source; a token ends inside it, and one
    /// that is not an error is not empty and ends on a char boundary.
    fn next_token(&mut self) -> (r: Option<(bool, usize)>)
        ensures
            stream_text(*final(self)) == stream_text(*old(self)),
            r is None <==> stream_at(*old(self)) == stream_text(*old(self)).len(),
            r matches Some((error, end)) ==> {
                &&& stream_at(*old(self)) <= end <= stream_text(*old(self)).len()
                &&& stream_at(*final(self)) == end
                &&& !error ==> stream_at(*old(self)) < end && is_char_boundary(
                    stream_text(*old(self)),
                    end as int,
                )
            },
    ;

    /// Starts the next token at `at`, a char boundary of the source.
    fn resume(&mut self, at: usize)
        requires
            at <= stream_text(*old(self)).len(),
            is_char_boundary(stream_text(*old(self)), at as int),
        ensures
            stream_text(*final(self)) == stream_text(*old(self)),
            stream_at(*final(self)) == at,
    ;

    /// The kind of the token just read, whose lexeme is `start..end`.
    fn kind(&mut self, start: usize, end: usize) -> (r: SyntaxKind)
        ensures
            stream_text(*final(self)) == stream_text(*old(self)),
            stream_at(*final(self)) == stream_at(*old(self)),
    ;
}

// rowan's text range, opaque: `push_lexeme` makes it, `lexeme_span` reads it.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTextRange(TextRange);

// A lexeme, opaque: the proofs read only the span `push_lexeme` gave it.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExLexeme(Lexeme);

/// The bytes lexeme `l` covers, as `push_lexeme` made it. Trusted, with
/// `push_lexeme` (docs/internal/proofs.md).
pub uninterp spec fn lexeme_span(l: Lexeme) -> (int, int);

/// The lexemes' spans tile `b` up to `pos`: in order, each non-empty, the
/// first from 0, each from where the last ended, each ending on a char
/// boundary, and the last at `pos`.
pub open spec fn tiles(spans: Seq<(int, int)>, b: Seq<u8>, pos: int) -> bool {
    &&& spans.len() == 0 ==> pos == 0
    &&& spans.len() > 0 ==> spans[0].0 == 0 && spans.last().1 == pos
    &&& forall|k: int|
        0 <= k < spans.len() ==> #[trigger] spans[k].0 < spans[k].1 && is_char_boundary(
            b,
            spans[k].1,
        )
    &&& forall|k: int| 0 <= k < spans.len() - 1 ==> #[trigger] spans[k].1 == spans[k + 1].0
}

/// `lexemes` tile the source `b` (`tiles`, to its end).
pub open spec fn tiled(lexemes: Seq<Lexeme>, b: Seq<u8>) -> bool {
    tiles(lexemes.map_values(|l: Lexeme| lexeme_span(l)), b, b.len() as int)
}

/// One more span from where the last ended keeps the tiling.
pub proof fn lemma_tiles_push(spans: Seq<(int, int)>, b: Seq<u8>, pos: int, end: int)
    requires
        tiles(spans, b, pos),
        pos < end,
        is_char_boundary(b, end),
    ensures
        tiles(spans.push((pos, end)), b, end),
{
    let t = spans.push((pos, end));
    assert forall|k: int| 0 <= k < t.len() - 1 implies #[trigger] t[k].1 == t[k + 1].0 by {
        if k == spans.len() - 1 {
            assert(t[k] == spans.last());
        }
    }
    assert forall|k: int| 0 <= k < t.len() implies #[trigger] t[k].0 < t[k].1 && is_char_boundary(
        b,
        t[k].1,
    ) by {
        if k < spans.len() {
            assert(t[k] == spans[k]);
        }
    }
}

/// The lexemes of a tiling are in order: each starts at or after the end of
/// every one before it, so their starts increase strictly. A callback logos
/// runs for a token runs at the token's start, so each scan a language's
/// callbacks make over one `lex` starts further on than the last (error
/// tokens included: `lex` resumes the same lexer state after them).
pub proof fn lemma_tiles_ordered(spans: Seq<(int, int)>, b: Seq<u8>, pos: int)
    requires
        tiles(spans, b, pos),
    ensures
        forall|i: int, j: int|
            0 <= i < j < spans.len() ==> #[trigger] spans[i].1 <= #[trigger] spans[j].0,
        forall|i: int, j: int|
            0 <= i < j < spans.len() ==> #[trigger] spans[i].0 < #[trigger] spans[j].0,
{
    assert forall|i: int, j: int| 0 <= i < j < spans.len() implies #[trigger] spans[i].1
        <= #[trigger] spans[j].0 by {
        lemma_tiles_gap(spans, b, pos, i, j);
    }
}

/// `lemma_tiles_ordered`, for one pair, by induction on the distance.
proof fn lemma_tiles_gap(spans: Seq<(int, int)>, b: Seq<u8>, pos: int, i: int, j: int)
    requires
        tiles(spans, b, pos),
        0 <= i < j < spans.len(),
    ensures
        spans[i].1 <= spans[j].0,
    decreases j - i,
{
    if j > i + 1 {
        lemma_tiles_gap(spans, b, pos, i, j - 1);
        assert(spans[j - 1].0 < spans[j - 1].1);
        assert(spans[j - 1].1 == spans[j].0);
    } else {
        assert(spans[i].1 == spans[i + 1].0);
    }
}

/// Lexemes of a re-kinded copy: the same spans in the same order tile what
/// the first tiled.
pub proof fn lemma_tiled_rekinded(a: Seq<Lexeme>, b: Seq<Lexeme>, source: Seq<u8>)
    requires
        tiled(a, source),
        a.len() == b.len(),
        forall|k: int| 0 <= k < a.len() ==> lexeme_span(#[trigger] b[k]) == lexeme_span(a[k]),
    ensures
        tiled(b, source),
{
    assert(b.map_values(|l: Lexeme| lexeme_span(l)) =~= a.map_values(|l: Lexeme| lexeme_span(l)));
}

/// A logos token over a `str` source, as [`lex`] drives it: every type
/// `logos::Logos<'s, Source = str>` with `Default` extras is one (the impl
/// outside `verus!`, trusted), and nothing else is: the trait is sealed, so
/// `LogosTokens`' trusted contract is logos's and no other type's. Its
/// methods claim nothing to the proof: `LogosTokens`, the `TokenStream` over
/// them, states what logos promises.
///
/// ```compile_fail,E0277
/// // Not a logos token: the seal refuses it.
/// struct Mine;
/// impl<'s> opentide_parse::StrToken<'s> for Mine {
///     type Error = ();
///     type Lexer = ();
///     fn start(_: &'s str) {}
///     fn next(_: &mut ()) -> Option<Result<Self, ()>> {
///         None
///     }
///     fn end(_: &()) -> usize {
///         0
///     }
///     fn resume(_: &mut (), _: &'s str, _: usize) {}
/// }
/// ```
pub trait StrToken<'s>: Sized + sealed::Sealed<'s> {
    /// logos's error.
    type Error;

    /// logos's lexer of this token, over a `str` source.
    type Lexer;

    /// A lexer of `source`, at its start.
    fn start(source: &'s str) -> Self::Lexer;

    /// The next token, or `None` at the end of the source.
    fn next(lexer: &mut Self::Lexer) -> Option<Result<Self, Self::Error>>;

    /// Where the token read last ends.
    fn end(lexer: &Self::Lexer) -> usize;

    /// The lexer of `source` with `lexer`'s extras, its next token at `at`.
    fn resume(lexer: &mut Self::Lexer, source: &'s str, at: usize);
}

// A language's kinds and its nesting limit, as they are.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExGrammar(Grammar);

} // verus!

impl<'s> Input<'s> {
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

#[cfg(test)]
mod resume_tests {
    use super::*;

    /// `Glued` is what a lexer at the start reads of the byte order mark and `a`;
    /// started after the mark it reads `Plain`: the same end, a different token.
    #[derive(logos::Logos, Clone, Copy, Debug, PartialEq, Eq)]
    enum Token {
        #[token("\u{feff}a")]
        Glued,
        #[token("a")]
        Plain,
    }

    #[test]
    fn the_lexer_starts_after_a_byte_order_mark_over_the_same_source() {
        let kind = |token: Result<Token, ()>, _: &str| match token {
            Ok(Token::Glued) => SyntaxKind(1),
            Ok(Token::Plain) => SyntaxKind(2),
            Err(()) => SyntaxKind(3),
        };
        let lexemes = lex_bom::<Token>("\u{feff}a", SyntaxKind(9), kind);
        assert_eq!(
            lexemes,
            vec![
                Lexeme {
                    kind: SyntaxKind(9),
                    range: range(0, 3)
                },
                Lexeme {
                    kind: SyntaxKind(2),
                    range: range(3, 4)
                },
            ]
        );
    }
}
