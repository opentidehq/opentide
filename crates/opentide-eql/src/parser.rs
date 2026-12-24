//! EQL's grammar, as functions over [`opentide_parse::Parser`]. It follows
//! `grammars/tree-sitter-opentide-eql/grammar.js`, which `eql.ungram` restates as a tree:
//! a query (`sequence`, `sample`, `join` or `category where condition`), then pipes.
//!
//! Expressions are one Pratt loop. From the loosest: `or`, `and`, `not` and lineage
//! (`descendant of [...]`), a comparison (not associative), `+ -`, `* / %`, a unary sign, and
//! a predicate (`in`, `:`, `like`, `regex`) after a primary. A run of one operator level is
//! one flat node, so a 20,000-term `or` chain is two levels deep, not 20,000.
//!
//! Every keyword is reserved, in lower case only: a word whose text is one is re-kinded before
//! parsing, wherever it stands. `in~`, `like~` and `regex~` are operators, never the name of a
//! function, as other words that end in `~` are.
//!
//! Proved (docs/internal/proofs.md): the parser reports no error exactly on the queries that
//! `crate::grammar`, the grammar as a specification, accepts, but for a parse that hits a limit
//! and says so ([`parse`]). Each function's contract names the rule it reads.

#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::lexer::lex;
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use opentide_parse::rowan;
use opentide_parse::{
    CompletedMarker, Grammar, Input, Lexeme, Parse, Parser, TokenKind, TokenSet, build,
    debug_errors, debug_tree, set_kind,
};
#[cfg(verus_keep_ghost)]
use opentide_parse::{
    Cursor, Tok, eof_of, group_follows, kinds_of, lemma_tiled_rekinded, lemma_tokens_in,
    lexeme_span, limited, tiled, tokens_in, tokens_of, unread,
};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// Nesting deeper than this is one error. A level is a parenthesis, a call, a sign, a `not`, a
/// list, a subquery, or an operand under an operator of a looser level (so `(a or b == c` is
/// two levels in the parenthesis). The tree-sitter engine took 10,000 levels; the floor every language keeps is
/// `deep_queries`' `NESTING_CEILING` (1,000). Elasticsearch itself stops at 250 (the
/// `eql_expression_depth` check).
#[verus_verify]
pub const MAX_DEPTH: u32 = 1_024;

/// The toolkit's view of EQL's kinds.
#[verus_spec(ensures
    GRAMMAR.eof.0 == K::EOF.code(),
    unread(GRAMMAR) == g::unread(),
)]
pub const GRAMMAR: Grammar = Grammar {
    eof: K::EOF.raw(),
    error: K::ERROR.raw(),
    trivia: K::set(&[K::WHITESPACE, K::LINE_COMMENT, K::BLOCK_COMMENT]),
    max_depth: MAX_DEPTH,
};

/// The reserved words and their kinds.
const KEYWORDS: &[(&str, K)] = &[
    ("and", K::AND_KW),
    ("any", K::ANY_KW),
    ("by", K::BY_KW),
    ("false", K::FALSE_KW),
    ("in", K::IN_KW),
    ("join", K::JOIN_KW),
    ("like", K::LIKE_KW),
    ("maxspan", K::MAXSPAN_KW),
    ("not", K::NOT_KW),
    ("null", K::NULL_KW),
    ("of", K::OF_KW),
    ("or", K::OR_KW),
    ("regex", K::REGEX_KW),
    ("sample", K::SAMPLE_KW),
    ("sequence", K::SEQUENCE_KW),
    ("true", K::TRUE_KW),
    ("until", K::UNTIL_KW),
    ("where", K::WHERE_KW),
    ("with", K::WITH_KW),
];

/// What may start an expression.
#[verus_spec(ensures forall|k: u16| #[trigger] EXPR_START@.contains(k) <==> k == K::NOT_KW.code() || k == K::L_PAREN.code() || k == K::MINUS.code() || k == K::PLUS.code() || k == K::NULL_KW.code() || k == K::TRUE_KW.code() || k == K::FALSE_KW.code() || k == K::NUMBER_TOKEN.code() || k == K::STRING_TOKEN.code() || k == K::WORD.code() || k == K::TILDE_WORD.code() || k == K::QUOTED_IDENT_TOKEN.code() || k == K::QUESTION.code())]
const EXPR_START: TokenSet = K::set(&[
    K::NOT_KW,
    K::L_PAREN,
    K::MINUS,
    K::PLUS,
    K::NULL_KW,
    K::TRUE_KW,
    K::FALSE_KW,
    K::NUMBER_TOKEN,
    K::STRING_TOKEN,
    K::WORD,
    K::TILDE_WORD,
    K::QUOTED_IDENT_TOKEN,
    K::QUESTION,
]);

/// What may start an expression that is no `not`: an operand of a comparison or tighter.
#[verus_spec(ensures true)]
const OPERAND_START: TokenSet = K::set(&[
    K::L_PAREN,
    K::MINUS,
    K::PLUS,
    K::NULL_KW,
    K::TRUE_KW,
    K::FALSE_KW,
    K::NUMBER_TOKEN,
    K::STRING_TOKEN,
    K::WORD,
    K::TILDE_WORD,
    K::QUOTED_IDENT_TOKEN,
    K::QUESTION,
]);

/// Where a failed expression stops: a rule above it takes these.
#[verus_spec(ensures true)]
const RECOVERY: TokenSet = K::set(&[
    K::R_PAREN,
    K::R_BRACK,
    K::COMMA,
    K::PIPE,
    K::BY_KW,
    K::WITH_KW,
    K::UNTIL_KW,
    K::WHERE_KW,
    K::AND_KW,
    K::OR_KW,
    K::L_BRACK,
    K::BANG_L_BRACK,
]);

#[verus_spec(ensures forall|k: u16| #[trigger] COMPARISON_OPS@.contains(k) <==> k == K::EQ_EQ.code() || k == K::NOT_EQ.code() || k == K::LT.code() || k == K::LT_EQ.code() || k == K::GT.code() || k == K::GT_EQ.code())]
const COMPARISON_OPS: TokenSet = K::set(&[K::EQ_EQ, K::NOT_EQ, K::LT, K::LT_EQ, K::GT, K::GT_EQ]);
#[verus_spec(ensures forall|k: u16| #[trigger] ADDITIVE_OPS@.contains(k) <==> k == K::PLUS.code() || k == K::MINUS.code())]
const ADDITIVE_OPS: TokenSet = K::set(&[K::PLUS, K::MINUS]);
#[verus_spec(ensures forall|k: u16| #[trigger] MULTIPLICATIVE_OPS@.contains(k) <==> k == K::STAR.code() || k == K::SLASH.code() || k == K::PERCENT.code())]
const MULTIPLICATIVE_OPS: TokenSet = K::set(&[K::STAR, K::SLASH, K::PERCENT]);
#[verus_spec(ensures forall|k: u16| #[trigger] CONSTANTS@.contains(k) <==> k == K::NULL_KW.code() || k == K::TRUE_KW.code() || k == K::FALSE_KW.code() || k == K::NUMBER_TOKEN.code() || k == K::STRING_TOKEN.code())]
const CONSTANTS: TokenSet = K::set(&[
    K::NULL_KW,
    K::TRUE_KW,
    K::FALSE_KW,
    K::NUMBER_TOKEN,
    K::STRING_TOKEN,
]);
#[verus_spec(ensures forall|k: u16| #[trigger] OPENS@.contains(k) <==> k == K::L_BRACK.code() || k == K::BANG_L_BRACK.code())]
const OPENS: TokenSet = K::set(&[K::L_BRACK, K::BANG_L_BRACK]);
#[verus_spec(ensures forall|k: u16| #[trigger] CATEGORY_NAMES@.contains(k) <==> k == K::WORD.code() || k == K::STRING_TOKEN.code())]
const CATEGORY_NAMES: TokenSet = K::set(&[K::WORD, K::STRING_TOKEN]);
#[verus_spec(ensures true)]
const SUBQUERY_STOP: TokenSet = K::set(&[K::R_BRACK, K::PIPE]);
#[verus_spec(ensures true)]
const CLOSE_STOP: TokenSet = K::set(&[K::PIPE, K::R_BRACK]);
#[verus_spec(ensures forall|k: u16| #[trigger] PIPE@.contains(k) <==> k == K::PIPE.code())]
const PIPE: TokenSet = K::set(&[K::PIPE]);
/// What a predicate's operator is, `in~`, `like~` and `regex~` by the kind they take.
#[verus_spec(ensures true)]
const PREDICATE_OPS: TokenSet = K::set(&[
    K::IN_KW,
    K::IN_TILDE,
    K::COLON,
    K::LIKE_KW,
    K::LIKE_TILDE,
    K::REGEX_KW,
    K::REGEX_TILDE,
]);

/// The operator levels, from the loosest. `not` and lineage are prefixes between `and` and a
/// comparison; their operand is a comparison or tighter.
#[verus_verify]
pub const OR: u8 = 1;
#[verus_verify]
pub const AND: u8 = 2;
#[verus_verify]
pub const COMPARISON: u8 = 4;
#[verus_verify]
pub const ADDITIVE: u8 = 5;
#[verus_verify]
pub const MULTIPLICATIVE: u8 = 6;
#[verus_verify]
pub const UNARY: u8 = 7;

/// Error messages the analysis words as its own.
#[verus_verify]
pub const EXPECTED_EXPRESSION: &str = "an expression is missing";
#[verus_verify]
pub const UNEXPECTED: &str = "unexpected token";

/// The keyword a lexeme is, when it is a word whose text is one. Claims
/// nothing: the kind does not move a lexeme's span.
#[verus_verify(external_body)]
fn keyword(source: &str, lexeme: &Lexeme) -> Option<rowan::SyntaxKind> {
    if lexeme.kind != K::WORD.raw() {
        return None;
    }
    let text = crate::cut(
        source,
        lexeme.range.start().into(),
        lexeme.range.end().into(),
    );
    KEYWORDS
        .iter()
        .find(|(word, _)| *word == text)
        .map(|(_, kind)| kind.raw())
}

/// Re-kinds the reserved words: Elasticsearch reserves every keyword, so a word with a
/// keyword's text is that keyword wherever it stands. The spans do not move: the lexemes
/// still tile the source.
#[verus_spec(r =>
    requires
        tiled(lexemes@, source.spec_bytes()),
    ensures
        tiled(r@, source.spec_bytes()),
)]
fn keywords(source: &str, lexemes: Vec<Lexeme>) -> Vec<Lexeme> {
    proof_decl! { let ghost lexed = lexemes@; }
    let mut lexemes = lexemes;
    let n = lexemes.len();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == lexed.len(),
            lexemes@.len() == n,
            i <= n,
            forall|k: int|
                0 <= k < n ==> lexeme_span(#[trigger] lexemes@[k]) == lexeme_span(lexed[k]),
        decreases n - i,
    ))]
    while i < n {
        if let Some(kind) = keyword(source, &lexemes[i]) {
            set_kind(&mut lexemes, i, kind);
        }
        i += 1;
    }
    proof! {
        lemma_tiled_rekinded(lexed, lexemes@, source.spec_bytes());
    }
    lexemes
}

/// `source`'s lexemes, keywords re-kinded. Trusted to be a function of the text (`lexemes_of`);
/// that they tile it is what `keywords` proves.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == lexemes_of(source@),
        tiled(r@, source.spec_bytes()),
)]
fn lexemes(source: &str) -> Vec<Lexeme> {
    keywords(source, lex(source))
}

/// Parses `source`: its errors say whether the grammar accepts the tokens of its lexemes.
#[verus_spec(r => ensures verdict(r, g::tokens(source@, lexemes_of(source@))))]
pub fn parse(source: &str) -> Parse {
    let grammar = GRAMMAR;
    let input = Input::new(source, lexemes(source), grammar);
    proof! {
        lemma_tokens_in(source@, lexemes_of(source@), g::unread());
    }
    source_file(&input)
}

/// Parses `input`: its errors say whether the grammar accepts its tokens.
#[verus_spec(r =>
    requires
        eof_of(*input).0 == K::EOF.code(),
        lexed(tokens_of(*input)),
    ensures
        verdict(r, tokens_of(*input)),
)]
fn source_file(input: &Input<'_>) -> Parse {
    let mut p = Parser::new(input);
    proof_decl! { let ghost begun = p@; }
    let root = p.start();
    if at(&mut p, K::PIPE) {
        p.error("a query is missing before the first pipe");
    } else if !p.at_eof() {
        query(&mut p);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(p),
            p@.follows(begun),
            begun.toks == tokens_of(*input),
            begun.errors.len() == 0,
            lexed(begun.toks),
            p@.cut() || if p@.errors.len() == 0 {
                g::accepts(begun.toks) == g::pipes(begun.toks, p@.pos)
            } else {
                !g::accepts(begun.toks)
            },
        decreases p@.left(),
    ))]
    while !p.at_eof() {
        if at(&mut p, K::PIPE) {
            pipe_stage(&mut p);
        } else {
            p.err_until(UNEXPECTED, PIPE);
        }
    }
    root.complete(&mut p, K::SOURCE_FILE.raw());
    build(input, p.finish())
}

/// The tree of `source` and its errors as indented text, for the snapshot tests.
#[allow(
    dead_code,
    reason = "the snapshot tests include this file by path and call it; the crate does not"
)]
pub fn debug(source: &str) -> String {
    let parse = parse(source);
    let root = SyntaxNode::new_root(parse.green.clone());
    let mut out = debug_tree(&root, |k| format!("{k:?}"));
    out.push_str(&debug_errors(&parse.errors, |k| {
        K::from_raw(k).describe().to_owned()
    }));
    out
}

// The rules that recurse (an expression, a call, a subquery) run about six frames deep per
// nesting level, and 1,024 levels must fit a 1 MB stack in a debug build. A `TokenSet` is 64
// bytes: one built or copied in a recursive rule's own frame stays there while the rule
// recurses. These helpers keep every set in a frame of their own, gone before the recursion.

/// Whether the current token is in `set` (recorded as expected, as `Parser::at_set`).
#[inline(never)]
#[verus_spec(r =>
    requires
        ready(*old(p)),
        !set@.contains(K::EOF.code()),
    ensures
        ready(*final(p)),
        final(p)@.quiet(old(p)@),
        r ==> live(*final(p)) && set@.contains(old(p)@.toks[old(p)@.pos].kind.0),
        !r && live(*old(p)) ==> final(p)@.halted || !set@.contains(
            old(p)@.toks[old(p)@.pos].kind.0,
        ),
)]
fn at_any(p: &mut Parser<'_>, set: &TokenSet) -> bool {
    p.at_set(*set)
}

/// Whether `kind` is in `set`.
#[inline(never)]
#[verus_spec(r => ensures r == set@.contains(kind.code()))]
fn in_set(set: &TokenSet, kind: K) -> bool {
    set.contains(kind.raw())
}

/// The tokens up to one of `stop`, in one error node.
#[inline(never)]
#[verus_spec(requires ready(*old(p)), ensures ready(*final(p)), fails(final(p)@, old(p)@))]
fn skip_until(p: &mut Parser<'_>, stop: &TokenSet) {
    p.err_until(UNEXPECTED, *stop);
}

#[verus_spec(r =>
    requires
        ready(*old(p)),
        kind.code() < K::EOF.code(),
    ensures
        ready(*final(p)),
        final(p)@.quiet(old(p)@),
        r ==> live(*final(p)) && g::on(old(p)@.toks, old(p)@.pos, kind),
        !r ==> final(p)@.halted || !g::on(old(p)@.toks, old(p)@.pos, kind),
)]
fn at(p: &mut Parser<'_>, kind: K) -> bool {
    p.at(kind.raw())
}

#[verus_spec(r =>
    requires
        ready(*old(p)),
        kind.code() < K::EOF.code(),
    ensures
        ready(*final(p)),
        r ==> live(*old(p)) && steps(final(p)@, old(p)@) && g::on(
            old(p)@.toks,
            old(p)@.pos,
            kind,
        ),
        !r ==> final(p)@.quiet(old(p)@) && (final(p)@.halted || !g::on(
            old(p)@.toks,
            old(p)@.pos,
            kind,
        )),
)]
fn eat(p: &mut Parser<'_>, kind: K) -> bool {
    p.eat(kind.raw())
}

#[verus_spec(r =>
    requires
        ready(*old(p)),
        kind.code() < K::EOF.code(),
    ensures
        ready(*final(p)),
        r ==> live(*old(p)) && steps(final(p)@, old(p)@) && g::on(
            old(p)@.toks,
            old(p)@.pos,
            kind,
        ),
        !r ==> fails(final(p)@, old(p)@) && (final(p)@.cut() || !g::on(
            old(p)@.toks,
            old(p)@.pos,
            kind,
        )),
)]
fn expect(p: &mut Parser<'_>, kind: K) -> bool {
    let found = eat(p, kind);
    if !found {
        p.error(missing(kind));
    }
    found
}

/// The message for a `kind` that is not there. Claims nothing: no proof reads a message.
#[inline(never)]
#[verus_verify(external_body)]
fn missing(kind: K) -> String {
    format!("missing {}", kind.describe())
}

/// The kind of the current token.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        forall|k: K|
            k.code() < K::EOF.code() ==> p@.cut() || #[trigger] g::on(p@.toks, p@.pos, k) == (r
                == k),
        r.code() < K::EOF.code() ==> live(*p) && g::on(p@.toks, p@.pos, r),
)]
fn current(p: &Parser<'_>) -> K {
    let raw = p.current();
    let kind = K::from_raw(raw);
    proof! {
        lemma_kinds();
    }
    kind
}

/// The current token in a node of its own.
#[verus_spec(requires ready(*old(p)), ensures ready(*final(p)), steps(final(p)@, old(p)@))]
fn leaf(p: &mut Parser<'_>, kind: K) -> CompletedMarker {
    let m = p.start();
    p.bump();
    m.complete(p, kind.raw())
}

/// An identifier, or an error.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        r ==> live(*old(p)) && steps(final(p)@, old(p)@) && g::on(
            old(p)@.toks,
            old(p)@.pos,
            K::WORD,
        ),
        !r ==> fails(final(p)@, old(p)@) && (final(p)@.cut() || !g::on(
            old(p)@.toks,
            old(p)@.pos,
            K::WORD,
        )),
)]
fn identifier(p: &mut Parser<'_>) -> bool {
    if at(p, K::WORD) {
        leaf(p, K::IDENTIFIER);
        true
    } else {
        p.error("a name is missing");
        false
    }
}

// ---- Queries ------------------------------------------------------------------------------

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::query(old(p)@.toks, old(p)@.pos)),
)]
fn query(p: &mut Parser<'_>) {
    match current(p) {
        K::SEQUENCE_KW => sequence(p),
        K::SAMPLE_KW => sample(p),
        K::JOIN_KW => join(p),
        _ => {
            let m = p.start();
            event_filter(p);
            m.complete(p, K::EVENT_QUERY.raw());
        }
    }
}

/// `category where condition`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::event_filter(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 4nat,
)]
fn event_filter(p: &mut Parser<'_>) {
    if at(p, K::ANY_KW) {
        leaf(p, K::ANY);
    } else if at_any(p, &CATEGORY_NAMES) {
        let m = p.start();
        if at(p, K::WORD) {
            leaf(p, K::IDENTIFIER);
        } else {
            leaf(p, K::STRING);
        }
        m.complete(p, K::EVENT_CATEGORY.raw());
    } else {
        p.error("an event category is missing");
    }
    if expect(p, K::WHERE_KW) {
        expr_bp(p, OR);
    }
}

#[verus_spec(
    requires
        ready(*old(p)),
        live(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::sequence(old(p)@.toks, old(p)@.pos + 1)),
)]
fn sequence(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump();
    if at(p, K::BY_KW) {
        join_keys(p);
        if at(p, K::WITH_KW) {
            sequence_params(p);
        }
    } else if at(p, K::WITH_KW) {
        sequence_params(p);
        if at(p, K::BY_KW) {
            join_keys(p);
        }
    }
    terms(p, K::SEQUENCE_TERM);
    if eat(p, K::UNTIL_KW) {
        term(p, K::SEQUENCE_TERM);
    }
    m.complete(p, K::SEQUENCE.raw());
}

#[verus_spec(
    requires
        ready(*old(p)),
        live(*old(p)),
        g::on(old(p)@.toks, old(p)@.pos, K::WITH_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::params(old(p)@.toks, old(p)@.pos)),
)]
fn sequence_params(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump();
    if expect(p, K::MAXSPAN_KW) && expect(p, K::EQ) {
        let unit = p.start();
        if at(p, K::NUMBER_TOKEN) {
            leaf(p, K::NUMBER);
            if at(p, K::WORD) {
                leaf(p, K::IDENTIFIER);
            }
        } else {
            p.error("a time span is missing");
        }
        unit.complete(p, K::TIME_UNIT.raw());
    }
    m.complete(p, K::SEQUENCE_PARAMS.raw());
}

#[verus_spec(
    requires
        ready(*old(p)),
        live(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::sample(old(p)@.toks, old(p)@.pos + 1)),
)]
fn sample(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump();
    if at(p, K::BY_KW) {
        join_keys(p);
    }
    terms(p, K::JOIN_TERM);
    m.complete(p, K::SAMPLE.raw());
}

#[verus_spec(
    requires
        ready(*old(p)),
        live(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::join(old(p)@.toks, old(p)@.pos + 1)),
)]
fn join(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump();
    if at(p, K::BY_KW) {
        join_keys(p);
    }
    // A join needs two terms: `join` with one is a syntax error, as in tree-sitter's grammar.
    if !terms(p, K::JOIN_TERM) {
        p.error("a second subquery `[ ... ]` is missing");
    }
    if eat(p, K::UNTIL_KW) {
        term(p, K::JOIN_TERM);
    }
    m.complete(p, K::JOIN.raw());
}

/// One term or more; whether there are more.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::terms(old(p)@.toks, old(p)@.pos, kind is SEQUENCE_TERM)),
        final(p)@.cut() || (g::term(old(p)@.toks, old(p)@.pos, kind is SEQUENCE_TERM) matches Some(
            e,
        ) ==> r == g::opens(old(p)@.toks, e)),
)]
fn terms(p: &mut Parser<'_>, kind: K) -> bool {
    proof_decl! {
        let ghost t = p@.toks;
        let ghost begun = p@;
        let ghost sequence = kind is SEQUENCE_TERM;
    }
    term(p, kind);
    let mut several = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            sequence == (kind is SEQUENCE_TERM),
            p@.follows(begun),
            p@.cut() || if p@.errors == begun.errors {
                &&& begun.pos < p@.pos
                &&& g::terms(t, begun.pos, sequence) == if g::opens(t, p@.pos) {
                    g::terms(t, p@.pos, sequence)
                } else {
                    Some(p@.pos)
                }
            } else {
                &&& p@.errors.len() > begun.errors.len()
                &&& g::terms(t, begun.pos, sequence) is None
            },
            p@.cut() || (g::term(t, begun.pos, sequence) matches Some(e) ==> if several {
                g::opens(t, e)
            } else {
                e == p@.pos
            }),
        decreases p@.left(),
    ))]
    while at_any(p, &OPENS) {
        term(p, kind);
        several = true;
    }
    several
}

/// `[...] by keys` and, in a sequence, `with runs=n`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(
            final(p)@,
            old(p)@,
            g::term(old(p)@.toks, old(p)@.pos, kind is SEQUENCE_TERM),
        ),
        live(*old(p)) && g::opens(old(p)@.toks, old(p)@.pos) ==> final(p)@.left()
            < old(p)@.left(),
)]
fn term(p: &mut Parser<'_>, kind: K) {
    let m = p.start();
    if !at_any(p, &OPENS) {
        m.abandon(p);
        p.error("a subquery `[ ... ]` is missing");
        return;
    }
    subquery(p);
    if at(p, K::BY_KW) {
        join_keys(p);
    }
    if matches!(kind, K::SEQUENCE_TERM) && at(p, K::WITH_KW) {
        let option = p.start();
        p.bump();
        if identifier(p) && expect(p, K::EQ) {
            if at(p, K::NUMBER_TOKEN) {
                leaf(p, K::NUMBER);
            } else {
                fail(p, "a number is missing");
            }
        }
        option.complete(p, K::TERM_OPTION.raw());
    }
    m.complete(p, kind.raw());
}

/// `[ category where condition ]` or `![ ... ]`, at `[` or `![`.
#[verus_spec(
    requires
        ready(*old(p)),
        live(*old(p)),
        g::opens(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::subquery(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 0nat,
)]
fn subquery(p: &mut Parser<'_>) {
    if !p.enter() {
        return;
    }
    let m = p.start();
    if at(p, K::BANG_L_BRACK) {
        leaf(p, K::MISSING_EVENT_OPEN);
    } else {
        p.bump();
    }
    event_filter(p);
    if !at(p, K::R_BRACK) && !p.at_eof() {
        skip_until(p, &SUBQUERY_STOP);
    }
    expect(p, K::R_BRACK);
    m.complete(p, K::SUBQUERY.raw());
    p.exit();
}

/// `by expr, expr, ...`.
#[verus_spec(
    requires
        ready(*old(p)),
        live(*old(p)),
        g::on(old(p)@.toks, old(p)@.pos, K::BY_KW),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::keys(old(p)@.toks, old(p)@.pos)),
)]
fn join_keys(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump();
    list(p);
    m.complete(p, K::JOIN_KEYS.raw());
}

/// `expr (, expr)*`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::list(old(p)@.toks, old(p)@.pos)),
)]
fn list(p: &mut Parser<'_>) {
    proof_decl! { let ghost begun = p@; }
    expr_bp(p, OR);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            listed(p@, begun, g::list(begun.toks, begun.pos)),
        decreases p@.left(),
    ))]
    while eat(p, K::COMMA) {
        expr_bp(p, OR);
    }
}

/// `| name arguments`.
#[verus_spec(
    requires
        ready(*old(p)),
        live(*old(p)),
        g::on(old(p)@.toks, old(p)@.pos, K::PIPE),
        lexed(old(p)@.toks),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || if final(p)@.errors == old(p)@.errors {
            g::pipes(old(p)@.toks, old(p)@.pos) == g::pipes(old(p)@.toks, final(p)@.pos)
        } else {
            &&& final(p)@.errors.len() > old(p)@.errors.len()
            &&& !g::pipes(old(p)@.toks, old(p)@.pos)
        },
)]
fn pipe_stage(p: &mut Parser<'_>) {
    proof_decl! { let ghost begun = p@; }
    let m = p.start();
    p.bump();
    if identifier(p) && at_any(p, &EXPR_START) {
        proof! {
            assert(p@.cut() || p@.pos == begun.pos + 2 && p@.errors == begun.errors);
            assert(!g::on(begun.toks, p@.pos, K::PIPE));
        }
        list(p);
    }
    proof! {
        g::lemma_start(begun.toks, begun.pos + 2);
        let t = begun.toks;
        let i = begun.pos;
        assert(p@.cut() || g::on(t, i + 1, K::WORD) || p@.errors.len() > begun.errors.len());
        assert(p@.cut() || !g::on(t, i + 1, K::WORD) || (if g::starts(t, i + 2) {
            eats(p@, begun, g::list(t, i + 2))
        } else {
            p@.pos == i + 2 && p@.errors == begun.errors
        }));
        assert(g::starts(t, i + 2) ==> i + 2 != t.len() && !g::on(t, i + 2, K::PIPE));
        if !p@.cut() {
            if !g::on(t, i + 1, K::WORD) {
                assert(!g::pipes(t, i));
            } else if !g::starts(t, i + 2) {
                assert(g::pipes(t, i) == ((i + 2 == t.len() || g::on(t, i + 2, K::PIPE))
                    && g::pipes(t, i + 2)));
            } else if let Some(e) = g::list(t, i + 2) {
                assert(g::ahead(t, i, e));
                assert(g::pipes(t, i) == g::pipes(t, e));
                assert(g::pipes(t, e) ==> e == t.len() || g::on(t, e, K::PIPE));
            } else {
                assert(!g::pipes(t, i));
            }
        }
    }
    if !p.at_eof() && !at(p, K::PIPE) {
        p.err_until(UNEXPECTED, PIPE);
    }
    m.complete(p, K::PIPE_STAGE.raw());
}

// ---- Expressions --------------------------------------------------------------------------

/// The infix level of the current token.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || g::operator(p@.toks, p@.pos) == match r {
            Some(level) => level as int,
            None => 0,
        },
        r matches Some(level) ==> live(*p) && OR <= level <= MULTIPLICATIVE && level != 3,
)]
fn infix(p: &Parser<'_>) -> Option<u8> {
    let kind = current(p);
    match kind {
        K::OR_KW => Some(OR),
        K::AND_KW => Some(AND),
        _ if in_set(&COMPARISON_OPS, kind) => Some(COMPARISON),
        _ if in_set(&ADDITIVE_OPS, kind) => Some(ADDITIVE),
        _ if in_set(&MULTIPLICATIVE_OPS, kind) => Some(MULTIPLICATIVE),
        _ => None,
    }
}

#[verus_verify]
fn level_kind(level: u8) -> K {
    match level {
        OR => K::OR_EXPRESSION,
        AND => K::AND_EXPRESSION,
        COMPARISON => K::COMPARISON,
        _ => K::BINARY_EXPRESSION,
    }
}

/// An expression whose operators are all at `min` or tighter.
///
/// An operand under an operator is one nesting level (`enter`): a parenthesis holding every
/// level, `(a or b and c == d + e * (...`, recurses through each, and its stack is bounded by
/// the levels it enters, not by its parentheses alone.
#[expect(
    clippy::too_many_lines,
    reason = "one loop and the proof steps between its lines"
)]
#[verus_spec(
    requires
        ready(*old(p)),
        OR <= min <= UNARY,
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::expr(old(p)@.toks, old(p)@.pos, min as int)),
    decreases old(p)@.left(), 3nat,
)]
fn expr_bp(p: &mut Parser<'_>, min: u8) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = g::expr(t, p@.pos, min as int);
    }
    let first = prefix(p, min);
    proof! {
        if !p@.cut() {
            g::lemma_tightest(t, begun.pos, min as int);
        }
    }
    let Some((mut lhs, mut ceiling)) = first else {
        return;
    };
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            OR <= min <= UNARY,
            ceiling <= MULTIPLICATIVE,
            p@.follows(begun),
            whole == g::expr(t, begun.pos, min as int),
            p@.cut() || if p@.errors == begun.errors {
                begun.pos < p@.pos && whole == g::rest(t, p@.pos, min as int, ceiling as int)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        ensures
            ready(*p),
            eats(p@, begun, whole),
        decreases p@.left(),
    ))]
    loop {
        // Records what may follow, for an error's expected set.
        expect_infix(p, min, ceiling);
        proof_decl! { let ghost before = p@; }
        let Some(level) = infix(p) else {
            proof! {
                if !before.cut() {
                    g::lemma_rest_skip(t, before.pos, min as int, ceiling as int, 0);
                }
            }
            break;
        };
        if level < min || level > ceiling {
            proof! {
                if !before.cut() && ceiling >= min {
                    g::lemma_rest_skip(t, before.pos, min as int, ceiling as int, min - 1);
                }
            }
            break;
        }
        proof! {
            if !before.cut() {
                g::lemma_rest_skip(t, before.pos, min as int, ceiling as int, level as int);
            }
        }
        let m = lhs.precede(p);
        let kind = level_kind(level);
        if level == COMPARISON {
            // Not associative: a comparison is no operand of another.
            p.bump();
            if p.enter() {
                expr_bp(p, ADDITIVE);
                p.exit();
            }
        } else {
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    ready(*p),
                    begun == old(p)@,
                    t == begun.toks,
                    OR <= level <= MULTIPLICATIVE,
                    level != 3,
                    level != COMPARISON,
                    live_at(before),
                    before.toks == t,
                    before.left() <= begun.left(),
                    p@.follows(before),
                    p@.cut() || if p@.errors == before.errors {
                        g::run(t, before.pos, level as int) == g::run(t, p@.pos, level as int)
                    } else {
                        &&& p@.errors.len() > before.errors.len()
                        &&& g::run(t, before.pos, level as int) is None
                    },
                invariant_except_break
                    p@.cut() || g::operator(t, p@.pos) == level,
                    p@.pos > before.pos || !p@.ended() || p@.halted,
                ensures
                    ready(*p),
                    p@.left() < before.left(),
                    reads(p@, before, g::run(t, before.pos, level as int)),
                decreases p@.left(),
            ))]
            loop {
                p.bump();
                if p.enter() {
                    expr_bp(p, level + 1);
                    p.exit();
                }
                if !at_level(p, level) {
                    break;
                }
            }
        }
        // Only a looser level may follow a run: `a and b == c` is no comparison's operand.
        ceiling = level - 1;
        lhs = m.complete(p, kind.raw());
    }
}

/// Records the infix operators from level `min` to `ceiling` as expected here.
#[inline(never)]
#[verus_spec(requires ready(*old(p)), ensures ready(*final(p)), final(p)@.quiet(old(p)@))]
fn expect_infix(p: &mut Parser<'_>, min: u8, ceiling: u8) {
    if min <= OR && OR <= ceiling {
        p.at(K::OR_KW.raw());
    }
    if min <= AND && AND <= ceiling {
        p.at(K::AND_KW.raw());
    }
    if min <= COMPARISON && COMPARISON <= ceiling {
        p.at_set(COMPARISON_OPS);
    }
    if min <= ADDITIVE && ADDITIVE <= ceiling {
        p.at_set(ADDITIVE_OPS);
    }
    if min <= MULTIPLICATIVE && MULTIPLICATIVE <= ceiling {
        p.at_set(MULTIPLICATIVE_OPS);
    }
}

/// Whether the current token is an infix operator of `level`.
#[verus_spec(r =>
    requires
        ready(*p),
        level > 0,
    ensures
        r ==> live(*p),
        p@.cut() || r == (g::operator(p@.toks, p@.pos) == level),
)]
fn at_level(p: &Parser<'_>, level: u8) -> bool {
    match infix(p) {
        Some(found) => found == level,
        None => false,
    }
}

/// A prefix (`not`, lineage, a sign) or an operand with its predicate; and the loosest infix
/// level that may follow it.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        OR <= min <= UNARY,
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::tightest(old(p)@.toks, old(p)@.pos, min as int)),
        r is None ==> final(p)@.cut() || final(p)@.errors.len() > old(p)@.errors.len(),
        r matches Some((_, ceiling)) ==> ceiling == AND || ceiling == MULTIPLICATIVE,
        r matches Some((_, ceiling)) ==> final(p)@.cut() || (ceiling == AND) == (min <= COMPARISON
            && g::prefixed(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 2nat,
)]
fn prefix(p: &mut Parser<'_>, min: u8) -> Option<(CompletedMarker, u8)> {
    if min <= COMPARISON && at(p, K::NOT_KW) {
        let m = p.start();
        p.bump();
        if p.enter() {
            expr_bp(p, COMPARISON);
            p.exit();
        }
        return Some((m.complete(p, K::NOT_EXPRESSION.raw()), AND));
    }
    if min <= COMPARISON && at(p, K::WORD) && next_is(p, K::OF_KW) {
        let m = p.start();
        leaf(p, K::IDENTIFIER);
        p.bump();
        if at_any(p, &OPENS) {
            subquery(p);
        } else {
            p.error("a subquery `[ ... ]` is missing");
        }
        return Some((m.complete(p, K::RELATIONSHIP.raw()), AND));
    }
    if at_any(p, &ADDITIVE_OPS) {
        let m = p.start();
        p.bump();
        if p.enter() {
            expr_bp(p, UNARY);
            p.exit();
        }
        return Some((m.complete(p, K::UNARY_EXPRESSION.raw()), MULTIPLICATIVE));
    }
    let operand = primary(p, min)?;
    Some((predicate(p, operand), MULTIPLICATIVE))
}

/// Whether the token after the current one is a `kind`.
#[verus_spec(r =>
    requires
        ready(*p),
        kind.code() < K::EOF.code(),
    ensures
        r ==> live(*p) && g::on(p@.toks, p@.pos + 1, kind),
        !r ==> p@.cut() || !g::on(p@.toks, p@.pos + 1, kind),
)]
fn next_is(p: &Parser<'_>, kind: K) -> bool {
    p.nth(1).0 == kind.raw().0
}

/// `subject [not] in (...)`, or `subject : constant` (and `like`, `regex`, their `~` forms).
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::predicate(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 1nat,
)]
fn predicate(p: &mut Parser<'_>, subject: CompletedMarker) -> CompletedMarker {
    let negated = at(p, K::NOT_KW) && matches!(tilde_operator(p, 1), Some(K::IN_KW | K::IN_TILDE));
    let operator = if negated {
        tilde_operator(p, 1)
    } else {
        tilde_operator(p, 0)
    };
    let Some(operator) = operator else {
        return subject;
    };
    let m = subject.precede(p);
    if negated {
        p.bump();
    }
    p.bump_as(operator.raw());
    if matches!(operator, K::IN_KW | K::IN_TILDE) {
        parenthesized_list(p, true);
    } else if at(p, K::L_PAREN) {
        parenthesized_list(p, false);
    } else {
        constant(p);
    }
    m.complete(p, K::PREDICATE_EXPRESSION.raw())
}

/// The predicate operator `n` tokens ahead, as the kind it takes.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        n <= 1,
    ensures
        ready(*final(p)),
        final(p)@.quiet(old(p)@),
        r is Some ==> live(*final(p)) && old(p)@.pos + n < old(p)@.toks.len(),
        final(p)@.cut() || {
            let at = old(p)@.pos + n;
            &&& g::within(old(p)@.toks, at) == (r matches Some(op) && (op is IN_KW
                || op is IN_TILDE))
            &&& g::patterned(old(p)@.toks, at) == (r matches Some(op) && !(op is IN_KW
                || op is IN_TILDE))
        },
)]
fn tilde_operator(p: &mut Parser<'_>, n: usize) -> Option<K> {
    if n == 0 {
        p.at_set(PREDICATE_OPS);
    }
    let kind = K::from_raw(p.nth(n));
    proof! {
        lemma_kinds();
    }
    match kind {
        K::IN_KW | K::COLON | K::LIKE_KW | K::REGEX_KW => Some(kind),
        K::TILDE_WORD => tilde_kind(p.nth_text(n)),
        _ => None,
    }
}

/// The operator a word that ends in `~` is, as the kind it takes; the others name functions.
#[verus_spec(r =>
    ensures
        text@ == "in~"@ <==> r == Some(K::IN_TILDE),
        text@ == "like~"@ <==> r == Some(K::LIKE_TILDE),
        text@ == "regex~"@ <==> r == Some(K::REGEX_TILDE),
        r matches Some(op) ==> op is IN_TILDE || op is LIKE_TILDE || op is REGEX_TILDE,
)]
fn tilde_kind(text: &str) -> Option<K> {
    proof! {
        reveal_strlit("in~");
        reveal_strlit("like~");
        reveal_strlit("regex~");
    }
    if text == "in~" {
        Some(K::IN_TILDE)
    } else if text == "like~" {
        Some(K::LIKE_TILDE)
    } else if text == "regex~" {
        Some(K::REGEX_TILDE)
    } else {
        None
    }
}

/// `( item, item, ... )`: expressions after `in`, constants after a pattern operator.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(
            final(p)@,
            old(p)@,
            if g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN) {
                g::then(
                    old(p)@.toks,
                    if expressions {
                        g::list(old(p)@.toks, old(p)@.pos + 1)
                    } else {
                        g::constants(old(p)@.toks, old(p)@.pos + 1)
                    },
                    K::R_PAREN,
                )
            } else {
                None
            },
        ),
    decreases old(p)@.left(), 0nat,
)]
fn parenthesized_list(p: &mut Parser<'_>, expressions: bool) {
    if !expect(p, K::L_PAREN) || !p.enter() {
        return;
    }
    proof_decl! {
        let ghost begun = p@;
        let ghost whole = if expressions {
            g::list(begun.toks, begun.pos)
        } else {
            g::constants(begun.toks, begun.pos)
        };
    }
    if expressions {
        expr_bp(p, OR);
    } else {
        constant(p);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun.left() < old(p)@.left(),
            begun.follows(old(p)@),
            whole == if expressions {
                g::list(begun.toks, begun.pos)
            } else {
                g::constants(begun.toks, begun.pos)
            },
            if expressions {
                listed(p@, begun, whole)
            } else {
                constants_so_far(p@, begun, whole)
            },
        decreases p@.left(),
    ))]
    while eat(p, K::COMMA) {
        if expressions {
            expr_bp(p, OR);
        } else {
            constant(p);
        }
    }
    close(p, K::R_PAREN);
    p.exit();
}

/// `)` or `]`; anything before it is one error node.
#[verus_spec(
    requires
        ready(*old(p)),
        kind.code() < K::EOF.code(),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::then(old(p)@.toks, Some(old(p)@.pos), kind)),
)]
fn close(p: &mut Parser<'_>, kind: K) {
    if !at(p, kind) && !p.at_eof() && !p.at_set(CLOSE_STOP) {
        // `kind` is a closing token; a node kind is never the current token.
        let stop = match TokenKind::new(kind.raw()) {
            Some(kind) => CLOSE_STOP.with(kind),
            None => CLOSE_STOP,
        };
        p.err_until(UNEXPECTED, stop);
    }
    expect(p, kind);
}

/// `null`, a number, `true`, `false` or a string.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(
            final(p)@,
            old(p)@,
            if g::constant(old(p)@.toks, old(p)@.pos) {
                Some(old(p)@.pos + 1)
            } else {
                None
            },
        ),
        r is None ==> final(p)@.cut() || final(p)@.errors.len() > old(p)@.errors.len(),
)]
fn constant(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    let node = match current(p) {
        K::NULL_KW => K::NULL,
        K::TRUE_KW | K::FALSE_KW => K::BOOLEAN,
        K::NUMBER_TOKEN => K::NUMBER,
        K::STRING_TOKEN => K::STRING,
        _ => {
            p.at_set(CONSTANTS);
            fail(p, "a constant is missing");
            return None;
        }
    };
    Some(leaf(p, node))
}

/// An error before the current token, which is wrapped in an error node unless a rule above
/// takes it.
#[verus_spec(requires ready(*old(p)), ensures ready(*final(p)), fails(final(p)@, old(p)@))]
fn fail(p: &mut Parser<'_>, message: &str) {
    p.err_recover(message, RECOVERY);
}

/// A constant, a call, a field or a parenthesized expression; `min` is the loosest level the
/// expression it stands in may take (`not` and lineage only down to a comparison).
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::primary(old(p)@.toks, old(p)@.pos)),
        r is None ==> final(p)@.cut() || final(p)@.errors.len() > old(p)@.errors.len(),
    decreases old(p)@.left(), 1nat,
)]
fn primary(p: &mut Parser<'_>, min: u8) -> Option<CompletedMarker> {
    let kind = current(p);
    if in_set(&CONSTANTS, kind) {
        return constant(p);
    }
    match kind {
        K::L_PAREN => {
            if !p.enter() {
                return None;
            }
            let m = p.start();
            p.bump();
            expr_bp(p, OR);
            close(p, K::R_PAREN);
            p.exit();
            Some(m.complete(p, K::PARENTHESIZED_EXPRESSION.raw()))
        }
        K::WORD if at_call(p) => function_call(p),
        K::TILDE_WORD if at_call(p) => function_call(p),
        K::WORD | K::QUOTED_IDENT_TOKEN | K::QUESTION => Some(field(p)),
        _ => {
            missing_expression(p, min);
            None
        }
    }
}

/// Whether a call starts here: a function's name, then `(`.
#[inline(never)]
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> live(*p) && g::on(p@.toks, p@.pos + 1, K::L_PAREN),
        p@.cut() || r == (g::callee(p@.toks, p@.pos) && g::on(p@.toks, p@.pos + 1, K::L_PAREN)),
)]
fn at_call(p: &Parser<'_>) -> bool {
    proof! {
        lemma_kinds();
    }
    let callee = match current(p) {
        K::WORD => true,
        K::TILDE_WORD => tilde_kind(p.nth_text(0)).is_none(),
        _ => false,
    };
    callee && next_is(p, K::L_PAREN)
}

/// "an expression is missing", expecting what may start one at level `min`.
#[inline(never)]
#[verus_spec(requires ready(*old(p)), ensures ready(*final(p)), fails(final(p)@, old(p)@))]
fn missing_expression(p: &mut Parser<'_>, min: u8) {
    p.at_set(if min > COMPARISON {
        OPERAND_START
    } else {
        EXPR_START
    });
    fail(p, EXPECTED_EXPRESSION);
}

#[verus_spec(r =>
    requires
        ready(*old(p)),
        live(*old(p)),
        old(p)@.cut() || g::callee(old(p)@.toks, old(p)@.pos),
        g::on(old(p)@.toks, old(p)@.pos + 1, K::L_PAREN),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::primary(old(p)@.toks, old(p)@.pos)),
        r is None ==> final(p)@.cut(),
    decreases old(p)@.left(), 0nat,
)]
fn function_call(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    if !p.enter() {
        return None;
    }
    let m = p.start();
    if at(p, K::TILDE_WORD) {
        leaf(p, K::CASE_INSENSITIVE_NAME);
    } else {
        leaf(p, K::IDENTIFIER);
    }
    p.bump();
    if !at(p, K::R_PAREN) {
        proof_decl! { let ghost begun = p@; }
        // `list`, inline: one frame less per nested call.
        expr_bp(p, OR);
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ready(*p),
                begun.left() < old(p)@.left(),
                begun.follows(old(p)@),
                listed(p@, begun, g::list(begun.toks, begun.pos)),
            decreases p@.left(),
        ))]
        while eat(p, K::COMMA) {
            expr_bp(p, OR);
        }
    }
    close(p, K::R_PAREN);
    p.exit();
    Some(m.complete(p, K::FUNCTION_CALL.raw()))
}

/// `?a.b[0].`c``.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::field(old(p)@.toks, old(p)@.pos)),
)]
fn field(p: &mut Parser<'_>) -> CompletedMarker {
    proof_decl! { let ghost begun = p@; }
    let m = p.start();
    if at(p, K::QUESTION) {
        leaf(p, K::OPTIONAL_MARKER);
    }
    name_part(p);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            p@.follows(begun),
            p@.cut() || if p@.errors == begun.errors {
                &&& begun.pos < p@.pos
                &&& g::field(begun.toks, begun.pos) == g::path(begun.toks, p@.pos)
            } else {
                &&& p@.errors.len() > begun.errors.len()
                &&& g::field(begun.toks, begun.pos) is None
            },
        ensures
            ready(*p),
            eats(p@, begun, g::field(begun.toks, begun.pos)),
        decreases p@.left(),
    ))]
    loop {
        if at(p, K::DOT) {
            p.bump();
            name_part(p);
        } else if at(p, K::INDEX_TOKEN) {
            leaf(p, K::INDEX);
        } else {
            break;
        }
    }
    m.complete(p, K::FIELD.raw())
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(
            final(p)@,
            old(p)@,
            if g::name(old(p)@.toks, old(p)@.pos) {
                Some(old(p)@.pos + 1)
            } else {
                None
            },
        ),
)]
fn name_part(p: &mut Parser<'_>) {
    if at(p, K::WORD) {
        leaf(p, K::IDENTIFIER);
    } else if at(p, K::QUOTED_IDENT_TOKEN) {
        leaf(p, K::QUOTED_IDENTIFIER);
    } else {
        fail(p, "a field name is missing");
    }
}

// The contract: what the code above is proved against, with `crate::grammar`. Ghost only, erased
// from a normal build.
verus! {

broadcast use group_follows;

/// The lexemes of `source`, its keywords told apart: what `lexemes` returns.
pub uninterp spec fn lexemes_of(source: Seq<char>) -> Seq<Lexeme>;

/// What the errors of `parse` say of the tokens `t`.
pub open spec fn verdict(parse: Parse, t: Seq<Tok>) -> bool {
    if parse.errors@.len() == 0 {
        // No error: the grammar accepts, whatever the limits did.
        g::accepts(t)
    } else {
        // An error: the grammar refuses, or an error says which limit was hit.
        !g::accepts(t) || limited(kinds_of(parse.errors@))
    }
}

/// No token has the kind that stands for the end.
spec fn lexed(t: Seq<Tok>) -> bool {
    forall|i: int| 0 <= i < t.len() ==> (#[trigger] t[i]).kind.0 != K::EOF.code()
}

/// What every rule needs, and keeps.
spec fn ready(p: Parser<'_>) -> bool {
    p.wf() && p@.eof.0 == K::EOF.code()
}

/// The parser is at a token, and will consume it.
spec fn live(p: Parser<'_>) -> bool {
    live_at(p@)
}

spec fn live_at(at: Cursor) -> bool {
    !at.halted && at.pos < at.toks.len()
}

/// `new` is one token past `old`, if one was left.
spec fn steps(new: Cursor, old: Cursor) -> bool {
    &&& new.follows(old)
    &&& live_at(old) ==> new.left() < old.left()
    &&& new.cut() || new.errors == old.errors && new.pos == if live_at(old) {
        old.pos + 1
    } else {
        old.pos
    }
}

/// `new` is what the parser is after reading a rule from `old`: at the end the
/// grammar gives it, with no error, or with an error when the grammar has
/// none. A limit that cuts the parse short leaves both open.
spec fn reads(new: Cursor, old: Cursor, end: Option<int>) -> bool {
    &&& new.follows(old)
    &&& new.cut() || match end {
        Some(e) => new.pos == e && new.errors == old.errors,
        None => new.errors.len() > old.errors.len(),
    }
}

/// [`reads`], of a rule that is never empty.
spec fn eats(new: Cursor, old: Cursor, end: Option<int>) -> bool {
    &&& reads(new, old, end)
    &&& new.cut() || (end matches Some(e) ==> old.pos < e)
}

/// `new` has an error more than `old`.
spec fn fails(new: Cursor, old: Cursor) -> bool {
    new.follows(old) && (new.cut() || new.errors.len() > old.errors.len())
}

/// After an expression of the list that `begun` starts, whose end is `whole`.
spec fn listed(new: Cursor, begun: Cursor, whole: Option<int>) -> bool {
    &&& new.follows(begun)
    &&& new.cut() || if new.errors == begun.errors {
        &&& begun.pos < new.pos
        &&& whole == if g::on(begun.toks, new.pos, K::COMMA) {
            g::list(begun.toks, new.pos + 1)
        } else {
            Some(new.pos)
        }
    } else {
        new.errors.len() > begun.errors.len() && whole is None
    }
}

/// [`listed`], for a list of constants.
spec fn constants_so_far(new: Cursor, begun: Cursor, whole: Option<int>) -> bool {
    &&& new.follows(begun)
    &&& new.cut() || if new.errors == begun.errors {
        &&& begun.pos < new.pos
        &&& whole == if g::on(begun.toks, new.pos, K::COMMA) {
            g::constants(begun.toks, new.pos + 1)
        } else {
            Some(new.pos)
        }
    } else {
        new.errors.len() > begun.errors.len() && whole is None
    }
}

/// Two kinds with one number are one kind.
proof fn lemma_kinds()
    ensures
        forall|a: K, b: K| #[trigger] a.code() == #[trigger] b.code() ==> a == b,
{
}

} // verus!
