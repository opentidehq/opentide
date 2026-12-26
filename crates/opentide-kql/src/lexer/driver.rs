#[cfg(verus_keep_ghost)]
use super::_VERUS_VERIFIED_fix_spans;
#[cfg(verus_keep_ghost)]
use super::fix_k;
use super::{Token, fix_spans, kind_of};
use opentide_parse::{Grammar, Input, Lexeme, lex};
#[cfg(verus_keep_ghost)]
use opentide_parse::{eof_of, tiled, tokens_in, tokens_of, unread};
use rowan::TextSize;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// The kind of a token, or of logos's error, and its text. Claims nothing:
/// the kind does not move a lexeme's span.
#[verus_verify(external_body)]
fn token_kind(token: Result<Token, ()>, text: &str) -> rowan::SyntaxKind {
    kind_of(token, text).raw()
}

/// Lexes `source`: every byte is in one lexeme (whitespace and comments
/// are trivia, a character no token takes is an `ERROR_TOKEN`).
#[verus_spec(r => ensures tiled(r@, source.spec_bytes()))]
pub(crate) fn lex_kql(source: &str) -> Vec<Lexeme> {
    lex_kql_indexing(source, &[])
}

/// The parser's input: `source`'s lexemes ([`lex_kql_indexing`]), which tile
/// it.
#[verus_spec(r =>
    ensures
        tokens_of(r) == tokens_in(source@, lexemes_of(source@, index_at@), unread(grammar)),
        eof_of(r) == grammar.eof,
)]
pub(crate) fn input<'s>(source: &'s str, index_at: &[TextSize], grammar: Grammar) -> Input<'s> {
    Input::new(source, lexemes(source, index_at), grammar)
}

/// [`lex_kql_indexing`]. Trusted to be a function of the text and of `index_at`
/// (`lexemes_of`); that the lexemes tile the text is what [`lex_kql_indexing`] proves.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == lexemes_of(source@, index_at@),
        tiled(r@, source.spec_bytes()),
)]
fn lexemes(source: &str, index_at: &[TextSize]) -> Vec<Lexeme> {
    lex_kql_indexing(source, index_at)
}

/// [`lex_kql`], reading the brackets that open at `index_at` (sorted) the
/// other way: as an index (`[`, a string, `]`) where it reads a quoted name,
/// and as a quoted name where it reads an index. The parser reads either cut
/// the same (#5430), and asks for the other only to give a tree its usual
/// shape: a name after a value as one token (`parse a with "x" ['b']`), an
/// index after a keyword used as a column as three (`step['x']`).
#[verus_spec(r => ensures tiled(r@, source.spec_bytes()))]
pub(crate) fn lex_kql_indexing(source: &str, index_at: &[TextSize]) -> Vec<Lexeme> {
    proof_decl! { let tracked mut reads: Ghost<int> = Ghost(0); }
    proof_with! { Tracked(&mut reads) }
    lex_kql_reading(source, index_at)
}

/// [`lex_kql_indexing`], counting in `reads` the bytes of the source its
/// post-pass reads ([`fix_up`]): at most `fix_k() = 4` for each byte. The
/// scans logos's callbacks make are counted in its `extras` (`Memo::work`),
/// which the driver does not hand back: their bound, at most `work_c() = 4`
/// a byte, is `lex_reads_linear`, over logos's run as trusted
/// (docs/internal/proofs.md).
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    ensures
        tiled(r@, source.spec_bytes()),
        old(reads)@ <= final(reads)@ <= old(reads)@ + fix_k() * source.spec_bytes().len(),
)]
fn lex_kql_reading(source: &str, index_at: &[TextSize]) -> Vec<Lexeme> {
    let lexemes = lex::<Token>(source, token_kind);
    proof_with! { Tracked(reads) }
    fix_up(source, lexemes, index_at)
}

/// What the lexer cannot decide on one token, decided on its neighbours (the
/// tree-sitter lexer knew which tokens its grammar could take here):
///
/// - a name that starts with a hyphen keyword (`top-nestedb`) is a
///   subtraction (`top - nestedb`), so it is split;
/// - `['k']` after a value (`d['k']`, `d.['k']`) is an index, not a quoted
///   name, and one in a `dynamic(...)` is a list: `[`, the string and `]`.
///
/// It reads at most `fix_k() = 4` bytes of the source for each byte of
/// it, added to `reads` (`fix_spans`).
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        tiled(lexemes@, source.spec_bytes()),
    ensures
        tiled(r@, source.spec_bytes()),
        old(reads)@ <= final(reads)@ <= old(reads)@ + fix_k() * source.spec_bytes().len(),
)]
pub(super) fn fix_up(source: &str, lexemes: Vec<Lexeme>, index_at: &[TextSize]) -> Vec<Lexeme> {
    proof_with! { => Ghost(read) }
    let out = fix_spans(source, &lexemes, index_at);
    proof! {
        *reads = Ghost(reads@ + read);
    }
    out
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The lexemes of `source`, with the brackets that open at `index_at` read the
/// other way: what `lexemes` returns.
pub uninterp spec fn lexemes_of(source: Seq<char>, index_at: Seq<TextSize>) -> Seq<Lexeme>;

// The logos token, opaque to the proofs: the driver only names it.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub(super) struct ExToken(Token);

} // verus!
