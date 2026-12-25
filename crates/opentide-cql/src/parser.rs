//! CQL's grammar as functions over [`opentide_parse::Parser`]: the rules of `crate::grammar`, into
//! the tree that `cql.ungram` states.
//!
//! Precedence, from CrowdStrike's grammar subset: `not`/`!` binds tightest, then `or`, then
//! `and` and juxtaposition, then `|`. Runs of `and` (or juxtaposed filters), runs of `or`, and
//! runs of one level of binary operators are each one flat node, so a 20,000-term chain is not
//! 20,000 levels deep. Every rule that recurses calls [`Parser::enter`].
//!
//! The lexer (`lexer.rs`) has already told words from patterns, calls and assignment fields
//! by the grammar's mode, so the parser reads token kinds and re-kinds a word as a keyword
//! where the grammar expects one (`case`, `match`, `like`, `true`, `false`, and `and`, `or`,
//! `not` in any case).
//!
//! Proved (docs/internal/proofs.md): the parser reports no error exactly on the queries that
//! `crate::grammar`, the grammar as a specification, accepts, but for a parse that hits a limit
//! and says so (`read`). Each function's contract names the rule it reads.

#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::lexer;
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use opentide_parse::{CompletedMarker, Grammar, Input, Lexeme, Marker, Parse, Parser, build};
#[cfg(verus_keep_ghost)]
use opentide_parse::{
    Cursor, Tok, eof_of, group_follows, kinds_of, lemma_tokens_in, limited, tiled, tokens_in,
    tokens_of, touching, unread,
};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// Nesting deeper than this is one error. tree-sitter took 10,000 levels; the floor every
/// language keeps is `deep_queries`' `NESTING_CEILING` (1,000), and no more: a call with a
/// negated call in its argument (`f(!`) opens four tree nodes per level, so 1,000 such levels
/// stay under the toolkit's `TREE_BUDGET` (4,032 nodes). Binary operators are not levels
/// (a chain is one flat node), so a call in an operand of each precedence in turn
/// (`f(a == b + c * !`) is up to seven nodes a level: the toolkit charges a level the nodes
/// it opens, so that shape stops at about 570 levels with one `TooDeep` naming its budget
/// (`TREE_BUDGET`), never `TreeTooDeep` or an overflow (`parser_depth`, #1427).
#[verus_verify]
pub const MAX_DEPTH: u32 = 1_000;

#[verus_verify]
pub const UNEXPECTED: &str = "unexpected";
#[verus_verify]
pub const MISSING_PAREN: &str = "missing `)`";
#[verus_verify]
pub const MISSING_BRACE: &str = "missing `}`";
#[verus_verify]
pub const MISSING_BRACK: &str = "missing `]`";
#[verus_verify]
pub const NEVER_CLOSED_COMMENT: &str = "the block comment is never closed";
#[verus_verify]
pub const NEVER_CLOSED_REGEX: &str = "the regular expression is never closed";
#[verus_verify]
pub const EXPECTED_FILTER: &str = "a filter";
#[verus_verify]
pub const EXPECTED_STEP: &str = "a step";
#[verus_verify]
pub const EXPECTED_VALUE: &str = "a value";
#[verus_verify]
pub const EXPECTED_EXPR: &str = "an expression";
#[verus_verify]
pub const EXPECTED_CALL: &str = "a function call";
/// An array element that assigns something else than a call.
#[verus_verify]
const ASSIGNED_NO_CALL: &str = "`:=` in an array takes a function call, as in `[n := count()]`; assign another value in a step of its own";
#[verus_verify]
pub const EXPECTED_FIELD: &str = "a field";
#[verus_verify]
pub const EXPECTED_ARGUMENT: &str = "an argument";
#[verus_verify]
pub const EXPECTED_REGEX: &str = "a regular expression";
#[verus_verify]
pub const EXPECTED_NAME: &str = "a name";
#[verus_verify]
pub const EXPECTED_BRANCH: &str = "a match branch (`guard => pipeline`)";
#[verus_verify]
pub const FILTER_AFTER_ASSIGNMENT: &str = "a filter cannot follow an assignment without a pipe";

/// Whether `message` is one of the parser's "something is not closed" errors,
/// which stand at the end of the construct and not at a token.
#[must_use]
pub fn is_unclosed(message: &str) -> bool {
    [
        MISSING_PAREN,
        MISSING_BRACE,
        MISSING_BRACK,
        NEVER_CLOSED_COMMENT,
        NEVER_CLOSED_REGEX,
    ]
    .contains(&message)
}

/// The toolkit's kinds for CQL.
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

/// `source`'s lexemes. Trusted to be a function of the text (`lexemes_of`); that they tile it is
/// what `lexer::lex` proves.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == lexemes_of(source@),
        tiled(r@, source.spec_bytes()),
)]
fn lexemes(source: &str) -> Vec<Lexeme> {
    lexer::lex(source)
}

/// Parses `source`.
pub fn parse(source: &str) -> (SyntaxNode, Parse) {
    let parse = read(source);
    (SyntaxNode::new_root(parse.green.clone()), parse)
}

/// Reads `source`: its errors say whether the grammar accepts the tokens of its lexemes.
#[verus_spec(r =>
    ensures
        verdict(r, tokens_in(source@, lexemes_of(source@), g::unread())),
)]
fn read(source: &str) -> Parse {
    let grammar = GRAMMAR;
    let input = Input::new(source, lexemes(source), grammar);
    proof! {
        lemma_tokens_in(source@, lexemes_of(source@), g::unread());
    }
    query(&input)
}

/// Reads `input`: its errors say whether the grammar accepts its tokens.
#[verus_spec(r =>
    requires
        eof_of(*input).0 == K::EOF.code(),
        lexed(tokens_of(*input)),
    ensures
        verdict(r, tokens_of(*input)),
)]
fn query(input: &Input<'_>) -> Parse {
    proof! {
        reveal(g::pipeline);
        reveal(g::stages);
        reveal(g::steps);
    }
    let mut p = Parser::new(input);
    let root = p.start();
    if !p.at_eof() {
        pipeline(&mut p, true);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(p),
            p@.toks == tokens_of(*input),
            p@.cut() || g::accepts(p@.toks) == (p@.errors.len() == 0 && p@.pos == p@.toks.len()),
        decreases p@.left(),
    ))]
    while !p.at_eof() {
        proof! {
            reveal(g::pipeline);
            reveal(g::stages);
            reveal(g::steps);
        }
        p.err_and_bump(UNEXPECTED);
    }
    root.complete(&mut p, K::SOURCE_FILE.raw());
    build(input, p.finish())
}

// ---- Helpers -------------------------------------------------------------------------------

/// The `)` of a group, a call or a parenthesised expression. Where it is not, the token there
/// says which fault it is: the end, or the closer of an enclosing construct, is a missing `)`;
/// anything else (`test(a > 1 and b)`, `eval(x := a)`, `(a=1 | b=2)`, `rdns (a=1, b)`) is a
/// token that does not fit, and `)` would be the wrong fix. A `|` ends a call (`f( | g()`)
/// when `pipe_ends`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::then(old(p)@.toks, Some(old(p)@.pos), K::R_PAREN)),
)]
fn close_paren(p: &mut Parser<'_>, pipe_ends: bool) {
    if eat(p, K::R_PAREN) {
        return;
    }
    let k = current(p);
    let missing = p.at_eof()
        || matches!(k, K::R_BRACE | K::R_BRACK | K::SEMI)
        || (pipe_ends && matches!(k, K::PIPE));
    err(p, if missing { MISSING_PAREN } else { UNEXPECTED });
}

/// Consumes the closing token `k`, or records `message`.
#[verus_spec(
    requires
        ready(*old(p)),
        k.code() < K::EOF.code(),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::then(old(p)@.toks, Some(old(p)@.pos), k)),
)]
fn close(p: &mut Parser<'_>, k: K, message: &'static str) {
    if !eat(p, k) {
        err(p, message);
    }
}

/// A cold path that records `message`: the call sites of a recursive rule stay small (a debug
/// build gives every temporary of every call its own stack slot, and the recursion path is
/// what a 1 MB stack holds 1,000 levels of).
#[cold]
#[inline(never)]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.fails(old(p)@),
        final(p)@.pos == old(p)@.pos,
)]
fn err(p: &mut Parser<'_>, message: &'static str) {
    p.error(message);
}

/// As [`err`], where the message says what to write instead: it stands without the list of what
/// may follow there.
#[cold]
#[inline(never)]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.fails(old(p)@),
        final(p)@.pos == old(p)@.pos,
)]
fn advice(p: &mut Parser<'_>, message: &'static str) {
    p.error_with_advice(message);
}

/// The kind of the `n`th token ahead.
#[verus_spec(r =>
    requires
        ready(*p),
        n < 0xffff,
    ensures
        forall|k: K|
            k.code() < K::EOF.code() ==> p@.cut() || #[trigger] g::on(p@.toks, p@.pos + n, k) == (r
                == k),
        r.code() < K::EOF.code() ==> p@.live() && g::on(p@.toks, p@.pos + n, r),
)]
fn kind(p: &Parser<'_>, n: usize) -> K {
    let kind = K::from_raw(p.nth(n));
    proof! {
        lemma_kinds();
    }
    kind
}

/// The kind of the current token: [`kind`], in words the prover matches without arithmetic.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        forall|k: K|
            k.code() < K::EOF.code() ==> p@.cut() || #[trigger] g::on(p@.toks, p@.pos, k) == (r
                == k),
        r.code() < K::EOF.code() ==> p@.live() && g::on(p@.toks, p@.pos, r),
)]
fn current(p: &Parser<'_>) -> K {
    let current = kind(p, 0);
    proof! {
        assert forall|k: K| k.code() < K::EOF.code() implies p@.cut() || #[trigger] g::on(
            p@.toks,
            p@.pos,
            k,
        ) == (current == k) by {
            assert(g::on(p@.toks, p@.pos + 0, k) == g::on(p@.toks, p@.pos, k));
        }
    }
    current
}

/// Whether the current token is a `k`, which is then one the parser says it expected.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        k.code() < K::EOF.code(),
    ensures
        ready(*final(p)),
        final(p)@.quiet(old(p)@),
        r ==> old(p)@.live() && final(p)@.live() && g::on(old(p)@.toks, old(p)@.pos, k),
        final(p)@.cut() || r == g::on(old(p)@.toks, old(p)@.pos, k),
)]
fn at(p: &mut Parser<'_>, k: K) -> bool {
    p.at(k.raw())
}

/// Consumes the current token if it is a `k`.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        k.code() < K::EOF.code(),
    ensures
        ready(*final(p)),
        r ==> old(p)@.live() && g::on(old(p)@.toks, old(p)@.pos, k) && final(p)@.steps(old(p)@),
        !r ==> final(p)@.quiet(old(p)@) && (final(p)@.cut() || !g::on(
            old(p)@.toks,
            old(p)@.pos,
            k,
        )),
)]
fn eat(p: &mut Parser<'_>, k: K) -> bool {
    p.eat(k.raw())
}

/// Consumes `k`, or records "expected *what*" ([`Parser::expected`]).
#[verus_spec(r =>
    requires
        ready(*old(p)),
        k.code() < K::EOF.code(),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::then(old(p)@.toks, Some(old(p)@.pos), k)),
        r ==> old(p)@.live() && g::on(old(p)@.toks, old(p)@.pos, k) && final(p)@.steps(old(p)@),
        !r ==> final(p)@.fails(old(p)@) && final(p)@.pos == old(p)@.pos,
)]
fn expect_what(p: &mut Parser<'_>, k: K, what: &str) -> bool {
    let found = eat(p, k);
    if !found {
        expected(p, what);
    }
    found
}

#[cold]
#[inline(never)]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.fails(old(p)@),
        final(p)@.pos == old(p)@.pos,
)]
fn expected(p: &mut Parser<'_>, what: &str) {
    p.expected(what);
}

/// A node `node` that wraps the current token, read as `token`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.steps(old(p)@),
)]
fn wrap(p: &mut Parser<'_>, node: K, token: K) {
    let m = p.start();
    p.bump_as(token.raw());
    m.complete(p, node.raw());
}

/// Whether `text` is `word`, in any ASCII case. Trusted: `eq_ignore_ascii_case` has no
/// specification.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == g::is(text@, word@))]
fn is(text: &str, word: &str) -> bool {
    text.eq_ignore_ascii_case(word)
}

/// Whether `text` holds what a field's name does not, and a pattern may. Trusted, as [`is`].
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == g::patterned(text@))]
fn patterned(text: &str) -> bool {
    text.contains(['[', '*', '+', '-', ':', '/'])
}

/// Whether the number `text` has a sign in it. Trusted, as [`is`].
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == g::signed(text@))]
fn signed(text: &str) -> bool {
    text.contains(['+', '-'])
}

/// Whether `text` starts as a comment's `*`. Claims nothing: only a message depends on it.
#[verus_verify(external_body)]
fn starts_comment(text: &str) -> bool {
    text.starts_with('*')
}

/// Whether the `n`th token is the word `text` (lower case: CQL's `case`, `match`, `like`,
/// `true` and `false` are not case-insensitive).
#[verus_spec(r =>
    requires
        ready(*p),
        n < 0xfffe,
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::word(p@.toks, p@.pos + n, text@),
)]
fn word(p: &Parser<'_>, n: usize, text: &str) -> bool {
    matches!(kind(p, n), K::WORD) && p.nth_text(n) == text && !assigned_word(p, n)
}

/// `and`, `or` or `not` at the `n`th token, in any case: reserved in every position but before
/// `:=`, where it is a field.
#[verus_spec(r =>
    requires
        ready(*p),
        n < 0xfffe,
    ensures
        r is Some ==> p@.live(),
        p@.cut() || (r is Some) == g::reserved(p@.toks, p@.pos + n),
        p@.cut() || (r == Some(K::AND_KW)) == g::keyword(p@.toks, p@.pos + n, "and"@),
        p@.cut() || (r == Some(K::OR_KW)) == g::keyword(p@.toks, p@.pos + n, "or"@),
        p@.cut() || (r == Some(K::NOT_KW)) == g::keyword(p@.toks, p@.pos + n, "not"@),
)]
fn reserved(p: &Parser<'_>, n: usize) -> Option<K> {
    if !matches!(kind(p, n), K::WORD) {
        return None;
    }
    let text = p.nth_text(n);
    proof! {
        lemma_reserved(text@);
    }
    let keyword = if is(text, "and") {
        K::AND_KW
    } else if is(text, "or") {
        K::OR_KW
    } else if is(text, "not") {
        K::NOT_KW
    } else {
        return None;
    };
    if assigned_word(p, n) {
        None
    } else {
        Some(keyword)
    }
}

/// `and` at the current token.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::keyword(p@.toks, p@.pos, "and"@),
)]
fn and_at(p: &Parser<'_>) -> bool {
    matches!(reserved(p, 0), Some(K::AND_KW))
}

/// `or` at the current token.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::keyword(p@.toks, p@.pos, "or"@),
)]
fn or_at(p: &Parser<'_>) -> bool {
    matches!(reserved(p, 0), Some(K::OR_KW))
}

/// A word that may be a field, argument or identifier name: not `and`, `or`, `not`.
#[verus_spec(r =>
    requires
        ready(*p),
        n < 0xfffe,
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::plain(p@.toks, p@.pos + n),
)]
fn plain_word(p: &Parser<'_>, n: usize) -> bool {
    matches!(kind(p, n), K::WORD) && reserved(p, n).is_none()
}

/// A field followed by `:=`: the scanner reads any word there as the field of an assignment,
/// `and`, `or`, `not`, `like`, `match`, `true` and `false` included.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::assignment_at(p@.toks, p@.pos),
)]
fn assign_at(p: &Parser<'_>) -> bool {
    matches!(
        current(p),
        K::WORD | K::ASSIGN_FIELD_TOKEN | K::NUMBER_TOKEN | K::TAG_TOKEN | K::STRING_TOKEN
    ) && assigned_word(p, 0)
}

/// Whether the word or number at the `n`th token is an assignment's field: the scanner reads one
/// as `ASSIGN_FIELD_TOKEN` past the blanks before `:=`, but not past a comment
/// (`404 /* c */ := 1`), where it left a word or a number.
#[verus_spec(r =>
    requires
        ready(*p),
        n < 0xfffe,
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::assigned(p@.toks, p@.pos + n),
)]
fn assigned_word(p: &Parser<'_>, n: usize) -> bool {
    proof! {
        assert(p@.pos + (n + 1) == p@.pos + n + 1);
    }
    let next = kind(p, n + 1);
    matches!(next, K::COLON_EQ)
}

/// The field of an assignment that starts a step after a filter: a plain word or tag, as the
/// scanner reads one (a quoted name, an indexed one and a `*` are more free text there). The
/// current token is a word, a number or a tag.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == g::names_field(p@.toks, p@.pos),
)]
fn assigned_after_filter(p: &Parser<'_>) -> bool {
    assigned_word(p, 0) && !patterned(p.nth_text(0))
}

/// A field at the `n`th token: a word, a tag or a quoted string.
#[verus_spec(r =>
    requires
        ready(*p),
        n < 0xfffe,
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::field(p@.toks, p@.pos + n),
)]
fn field_at(p: &Parser<'_>, n: usize) -> bool {
    match kind(p, n) {
        K::WORD => reserved(p, n).is_none(),
        K::ASSIGN_FIELD_TOKEN | K::TAG_TOKEN | K::STRING_TOKEN => true,
        K::NUMBER_TOKEN => assigned_word(p, n),
        _ => false,
    }
}

/// `!` or `not` at the current token.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::negation(p@.toks, p@.pos),
)]
fn negation(p: &Parser<'_>) -> bool {
    matches!(current(p), K::BANG) || matches!(reserved(p, 0), Some(K::NOT_KW))
}

#[verus_spec(r =>
    requires
        ready(*p),
        n < 0xfffe,
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::boolean(p@.toks, p@.pos + n),
)]
fn boolean_at(p: &Parser<'_>, n: usize) -> bool {
    word(p, n, "true") || word(p, n, "false")
}

/// `true` or `false` at the current token: the keyword it is.
#[verus_spec(
    requires
        ready(*p),
)]
fn boolean_kind(p: &Parser<'_>) -> K {
    if word(p, 0, "true") {
        K::TRUE_KW
    } else {
        K::FALSE_KW
    }
}

/// A field (`field_name`, `tag` or `string`). A number is one only before `:=`, and `and`, `or`
/// and `not` too; every caller has checked ([`field_at`], [`assign_at`]).
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.cut() || g::field(old(p)@.toks, old(p)@.pos) || g::assignment_at(
            old(p)@.toks,
            old(p)@.pos,
        ),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, Some(old(p)@.pos + 1)),
)]
fn field(p: &mut Parser<'_>) {
    match current(p) {
        K::WORD | K::ASSIGN_FIELD_TOKEN | K::NUMBER_TOKEN => wrap(p, K::FIELD_NAME, K::WORD),
        K::TAG_TOKEN => wrap(p, K::TAG, K::TAG_TOKEN),
        K::STRING_TOKEN => wrap(p, K::STRING, K::STRING_TOKEN),
        _ => expected(p, EXPECTED_FIELD),
    }
}

/// `!` or `not` of a negation.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.steps(old(p)@),
)]
fn negation_token(p: &mut Parser<'_>) {
    if at(p, K::BANG) {
        p.bump();
    } else {
        wrap(p, K::NOT, K::NOT_KW);
    }
}

/// What follows a field at the current token, which decides the step.
#[verus_verify]
#[derive(Clone, Copy)]
enum Follow {
    Shorthand,
    Link,
    Match,
    Compare,
    /// `:=`, or what a field alone is followed by.
    Plain,
}

#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || match r {
            Follow::Shorthand => !g::boolean(p@.toks, p@.pos) && g::on(
                p@.toks,
                p@.pos + 1,
                K::EQ_TILDE,
            ),
            Follow::Link => !g::boolean(p@.toks, p@.pos) && g::on(
                p@.toks,
                p@.pos + 1,
                K::LT_EQ_GT,
            ),
            Follow::Match => !g::boolean(p@.toks, p@.pos) && g::word(
                p@.toks,
                p@.pos + 1,
                "match"@,
            ),
            Follow::Compare => g::compares(p@.toks, p@.pos + 1),
            Follow::Plain => !g::compares(p@.toks, p@.pos + 1) && (g::boolean(p@.toks, p@.pos) || !(
            g::on(p@.toks, p@.pos + 1, K::EQ_TILDE) || g::on(p@.toks, p@.pos + 1, K::LT_EQ_GT)
                || g::word(p@.toks, p@.pos + 1, "match"@))),
        },
)]
fn follow(p: &Parser<'_>) -> Follow {
    proof! {
        lemma_match_like();
    }
    // `true` and `false` are keywords: they name no field for these steps. `like :=` and
    // `match :=` are assignments, which the lexer reads as an assignment field, not a word.
    match kind(p, 1) {
        K::EQ_TILDE if !boolean_at(p, 0) => Follow::Shorthand,
        K::LT_EQ_GT if !boolean_at(p, 0) => Follow::Link,
        K::EQ | K::NOT_EQ | K::LT | K::LT_EQ | K::GT | K::GT_EQ => Follow::Compare,
        K::WORD if word(p, 1, "like") => Follow::Compare,
        K::WORD if word(p, 1, "match") && !boolean_at(p, 0) => Follow::Match,
        _ => Follow::Plain,
    }
}

// ---- Pipelines and steps -------------------------------------------------------------------

/// What a step was, for the rule that an assignment is followed only by an assignment or a
/// call when no pipe separates them.
#[verus_verify]
#[derive(Clone, Copy)]
pub enum Step {
    Filter,
    Call,
    Assign,
}

/// `|`? step (`|` step)*. The whole query may end with `|` (`top`); a nested pipeline may not.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        moves(final(p)@, old(p)@, g::pipeline(old(p)@.toks, old(p)@.pos, top)),
    decreases old(p)@.left(), 13nat,
)]
fn pipeline(p: &mut Parser<'_>, top: bool) {
    pipeline_in(p, top, false);
}

/// [`pipeline`]; `subquery`: the body of `{ ... }`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        moves(final(p)@, old(p)@, g::pipeline(old(p)@.toks, old(p)@.pos, top)),
    decreases old(p)@.left(), 12nat,
)]
fn pipeline_in(p: &mut Parser<'_>, top: bool, subquery: bool) {
    proof! {
        reveal(g::pipeline);
        reveal(g::stages);
        reveal(g::steps);
    }
    let m = p.start();
    let mut steps = false;
    eat(p, K::PIPE);
    // A step was read and nothing is left: the query ended in a `|`.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.left() <= old(p)@.left(),
            steps ==> p@.cut() || p@.pos > old(p)@.pos,
        invariant_except_break
            goes(
                p@,
                old(p)@,
                g::pipeline(old(p)@.toks, old(p)@.pos, top),
                if top && steps && p@.pos == p@.toks.len() {
                    Some(p@.pos)
                } else {
                    g::stages(p@.toks, p@.pos, top)
                },
            ),
        ensures
            moves(p@, old(p)@, g::pipeline(old(p)@.toks, old(p)@.pos, top)),
        decreases p@.left(),
    ))]
    loop {
        proof! {
            reveal(g::pipeline);
            reveal(g::stages);
            reveal(g::steps);
        }
        if run(p, top, subquery) {
            steps = true;
        } else if !(top && steps && p.at_eof()) {
            expected(p, EXPECTED_STEP);
        }
        if !eat(p, K::PIPE) {
            break;
        }
    }
    m.complete(p, K::PIPELINE.raw());
}

/// Whether the current token ends a nested pipeline.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == g::closes(p@.toks, p@.pos),
)]
fn closes(p: &Parser<'_>) -> bool {
    matches!(current(p), K::R_PAREN | K::R_BRACE | K::R_BRACK | K::SEMI)
}

/// Steps with no pipe between them; whether there was one.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::steps(old(p)@.toks, old(p)@.pos, top, None)),
        r ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || r == !g::stops(old(p)@.toks, old(p)@.pos, top),
        final(p)@.left() <= old(p)@.left(),
    decreases old(p)@.left(), 11nat,
)]
fn run(p: &mut Parser<'_>, top: bool, subquery: bool) -> bool {
    proof! {
        reveal(g::steps);
        reveal(g::step);
    }
    let mut any = false;
    let mut prev = None;
    // `kind`, not `at`: an empty step expects a step, not the `|` it found.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.left() <= old(p)@.left(),
            any ==> p@.left() < old(p)@.left() && (p@.cut() || !g::stops(old(p)@.toks, old(p)@.pos, top)),
            any == prev is Some,
            !any ==> p@ == old(p)@,
            goes(
                p@,
                old(p)@,
                g::steps(old(p)@.toks, old(p)@.pos, top, None),
                g::steps(p@.toks, p@.pos, top, prev),
            ),
        decreases p@.left(),
    ))]
    while !p.at_eof() && (top || !closes(p)) && !matches!(current(p), K::PIPE) {
        proof! {
            reveal(g::steps);
            reveal(g::step);
        }
        any = true;
        // A `,` starts no step: in a subquery (`join({ a | b, field=x)`) it is where the `}`
        // was due. The comma is skipped as any stray token is, so the subquery still ends at
        // the `}` the lexer's modes expect, and nothing after it is misread.
        if subquery && matches!(current(p), K::COMMA) {
            proof! {
                lemma_comma(p@.toks, p@.pos, prev);
            }
            p.err_and_bump(MISSING_BRACE);
            prev = Some(Step::Filter);
            continue;
        }
        prev = Some(step(p, prev));
    }
    any
}

/// What a step is, decided without recursing.
#[verus_verify]
#[derive(Clone, Copy)]
enum Next {
    Assignment,
    Call,
    Stats,
    Saved,
    Negated,
    Case,
    Shorthand,
    Link,
    Match,
    Filter,
}

/// What the step at the current token is, after `prev` (none at the start of a run).
#[inline(never)]
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == next(p@.toks, p@.pos, prev),
)]
fn classify(p: &Parser<'_>, prev: Option<Step>) -> Next {
    if assign_at(p)
        && (!matches!(prev, Some(Step::Filter))
            || !matches!(current(p), K::STRING_TOKEN) && assigned_after_filter(p))
    {
        return Next::Assignment;
    }
    match current(p) {
        K::FUNCTION_NAME_TOKEN => return Next::Call,
        K::L_BRACK => return Next::Stats,
        K::DOLLAR => return Next::Saved,
        K::BANG => {
            return if matches!(kind(p, 1), K::FUNCTION_NAME_TOKEN) {
                Next::Negated
            } else {
                Next::Filter
            };
        }
        K::WORD => {
            if matches!(kind(p, 1), K::FUNCTION_NAME_TOKEN) && negation(p) {
                return Next::Negated;
            }
            if word(p, 0, "case") {
                return Next::Case;
            }
        }
        _ => {}
    }
    if !field_at(p, 0) {
        return Next::Filter;
    }
    match follow(p) {
        Follow::Shorthand => Next::Shorthand,
        Follow::Link => Next::Link,
        Follow::Match => Next::Match,
        Follow::Compare | Follow::Plain => Next::Filter,
    }
}

/// One step, after `prev` (none at the start of a run).
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::step(old(p)@.toks, old(p)@.pos, prev)),
        final(p)@.cut() || r == g::leaves(old(p)@.toks, old(p)@.pos, prev),
    decreases old(p)@.left(), 10nat,
)]
fn step(p: &mut Parser<'_>, prev: Option<Step>) -> Step {
    proof! {
        reveal(g::step);
        reveal(g::filter);
        reveal(g::call_step);
        reveal(g::case);
        reveal(g::match_step);
        reveal(g::saved_query);
        reveal(g::call);
        reveal(g::expr);
        reveal(g::array);
    }
    match classify(p, prev) {
        Next::Assignment => {
            assignment(p);
            return Step::Assign;
        }
        Next::Call => {
            function_call(p);
        }
        Next::Stats => {
            array(p, K::STATS_SHORTHAND);
        }
        Next::Saved => saved_query(p),
        Next::Negated => negated_call(p),
        Next::Case => case_statement(p),
        Next::Shorthand => field_shorthand(p),
        Next::Link => link_constraint(p),
        Next::Match => match_statement(p),
        Next::Filter => {
            filter_step(p, matches!(prev, Some(Step::Assign)));
            return Step::Filter;
        }
    }
    Step::Call
}

/// A filter as a step; at the end of a token nothing else can start, one token is an error.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(
            final(p)@,
            old(p)@,
            if pending_assign {
                None
            } else {
                g::filter(old(p)@.toks, old(p)@.pos, true)
            },
        ),
    decreases old(p)@.left(), 9nat,
)]
fn filter_step(p: &mut Parser<'_>, pending_assign: bool) {
    if pending_assign {
        err(p, FILTER_AFTER_ASSIGNMENT);
    }
    if and_chain(p, true).is_none() {
        unexpected(p);
    }
}

#[cold]
#[inline(never)]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.fails(old(p)@),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
)]
fn unexpected(p: &mut Parser<'_>) {
    p.err_and_bump(UNEXPECTED);
}

// ---- Filters -------------------------------------------------------------------------------

/// Whether a filter operand may follow the last one with nothing between (an implicit `and`):
/// not where an assignment or `case` starts. A negated call, `match`, `<=>` and `=~` after a
/// filter are read as filters (and fail there), as tree-sitter reads them. `steps`: a step
/// may follow (not inside parentheses).
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::goes_on(p@.toks, p@.pos, steps),
)]
fn continues_chain(p: &Parser<'_>, steps: bool) -> bool {
    match current(p) {
        // `case` starts a step; inside parentheses there are no steps, it is a word.
        K::WORD => {
            !(assigned_after_filter(p)
                || matches!(reserved(p, 0), Some(K::AND_KW | K::OR_KW))
                || steps && word(p, 0, "case"))
        }
        K::TAG_TOKEN => !assigned_after_filter(p),
        K::BANG
        | K::STRING_TOKEN
        | K::PATTERN
        | K::SLASH
        | K::QUESTION
        | K::QUESTION_L_BRACE
        | K::L_PAREN => true,
        _ => false,
    }
}

/// `or`-runs joined by `and` or by juxtaposition: one flat node per run.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tries(final(p)@, old(p)@, g::filter(old(p)@.toks, old(p)@.pos, steps), r is Some),
    decreases old(p)@.left(), 8nat,
)]
fn and_chain(p: &mut Parser<'_>, steps: bool) -> Option<CompletedMarker> {
    proof! {
        reveal(g::filter);
        reveal(g::ands);
        reveal(g::or_filter);
    }
    let first = or_chain(p)?;
    if !(continues_chain(p, steps) || and_at(p)) {
        return Some(first);
    }
    Some(and_rest(p, first, steps))
}

#[inline(never)]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::ands(old(p)@.toks, old(p)@.pos, steps)),
        final(p)@.left() <= old(p)@.left(),
    decreases old(p)@.left(), 8nat,
)]
fn and_rest(p: &mut Parser<'_>, first: CompletedMarker, steps: bool) -> CompletedMarker {
    proof! {
        reveal(g::filter);
        reveal(g::ands);
        reveal(g::or_filter);
    }
    let m = first.precede(p);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.left() <= old(p)@.left(),
        invariant_except_break
            goes(
                p@,
                old(p)@,
                g::ands(old(p)@.toks, old(p)@.pos, steps),
                g::ands(p@.toks, p@.pos, steps),
            ),
        ensures
            p@.reads(old(p)@, g::ands(old(p)@.toks, old(p)@.pos, steps)),
        decreases p@.left(),
    ))]
    loop {
        proof! {
            reveal(g::filter);
            reveal(g::ands);
            reveal(g::or_filter);
        }
        if and_at(p) {
            wrap(p, K::AND, K::AND_KW);
        } else if !continues_chain(p, steps) {
            break;
        }
        if or_chain(p).is_none() {
            expected(p, EXPECTED_FILTER);
            break;
        }
    }
    m.complete(p, K::AND_FILTER.raw())
}

#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tries(final(p)@, old(p)@, g::or_filter(old(p)@.toks, old(p)@.pos), r is Some),
    decreases old(p)@.left(), 7nat,
)]
fn or_chain(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    proof! {
        reveal(g::or_filter);
        reveal(g::ors);
        reveal(g::unary);
    }
    let first = unary(p)?;
    if !or_at(p) {
        return Some(first);
    }
    Some(or_rest(p, first))
}

#[inline(never)]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::ors(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() <= old(p)@.left(),
    decreases old(p)@.left(), 7nat,
)]
fn or_rest(p: &mut Parser<'_>, first: CompletedMarker) -> CompletedMarker {
    proof! {
        reveal(g::or_filter);
        reveal(g::ors);
        reveal(g::unary);
    }
    let m = first.precede(p);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.left() <= old(p)@.left(),
        invariant_except_break
            goes(
                p@,
                old(p)@,
                g::ors(old(p)@.toks, old(p)@.pos),
                g::ors(p@.toks, p@.pos),
            ),
        ensures
            p@.reads(old(p)@, g::ors(old(p)@.toks, old(p)@.pos)),
        decreases p@.left(),
    ))]
    loop {
        proof! {
            reveal(g::or_filter);
            reveal(g::ors);
            reveal(g::unary);
        }
        if !or_at(p) {
            break;
        }
        wrap(p, K::OR, K::OR_KW);
        if unary(p).is_none() {
            expected(p, EXPECTED_FILTER);
            break;
        }
    }
    m.complete(p, K::OR_FILTER.raw())
}

/// `not`* then a primary filter. A negated call is a step, not an operand.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tries(final(p)@, old(p)@, g::unary(old(p)@.toks, old(p)@.pos), r is Some),
    decreases old(p)@.left(), 6nat,
)]
fn unary(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    proof! {
        reveal(g::unary);
        reveal(g::primary);
    }
    if negation(p) {
        if matches!(kind(p, 1), K::FUNCTION_NAME_TOKEN) || !p.enter() {
            return None;
        }
        let m = p.start();
        negation_token(p);
        if unary(p).is_none() {
            expected(p, EXPECTED_FILTER);
        }
        p.exit();
        return Some(m.complete(p, K::NOT_FILTER.raw()));
    }
    primary_filter(p)
}

#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.cut() || !g::negation(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        tries(final(p)@, old(p)@, g::primary(old(p)@.toks, old(p)@.pos), r is Some),
    decreases old(p)@.left(), 5nat,
)]
fn primary_filter(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    proof! {
        reveal(g::primary);
        reveal(g::filter);
    }
    if matches!(current(p), K::L_PAREN) {
        return paren_filter(p);
    }
    leaf_filter(p)
}

/// A filter with no nested rule inside.
#[inline(never)]
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tries(final(p)@, old(p)@, g::leaf(old(p)@.toks, old(p)@.pos), r is Some),
)]
fn leaf_filter(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    let k = current(p);
    if matches!(k, K::WORD) && boolean_at(p, 0) {
        let keyword = boolean_kind(p);
        return Some(node_of(p, K::BOOLEAN, keyword));
    }
    if field_at(p, 0) && matches!(follow(p), Follow::Compare) {
        return Some(field_filter(p));
    }
    match k {
        K::WORD if !plain_word(p, 0) => None,
        K::WORD
        | K::TAG_TOKEN
        | K::STRING_TOKEN
        | K::PATTERN
        | K::SLASH
        | K::QUESTION
        | K::QUESTION_L_BRACE => {
            let m = p.start();
            value_of(p, k);
            Some(m.complete(p, K::FREE_TEXT.raw()))
        }
        _ => None,
    }
}

#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN),
    ensures
        ready(*final(p)),
        tries(final(p)@, old(p)@, g::primary(old(p)@.toks, old(p)@.pos), r is Some),
    decreases old(p)@.left(), 4nat,
)]
fn paren_filter(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    proof! {
        reveal(g::primary);
        reveal(g::filter);
    }
    if !p.enter() {
        return None;
    }
    let m = p.start();
    p.bump();
    if and_chain(p, false).is_none() {
        expected(p, EXPECTED_FILTER);
    }
    close_paren(p, false);
    p.exit();
    Some(m.complete(p, K::PARENTHESIZED_FILTER.raw()))
}

/// `field (= | != | like | < | <= | > | >=) value`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.cut() || g::field(old(p)@.toks, old(p)@.pos) && g::compares(
            old(p)@.toks,
            old(p)@.pos + 1,
        ),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::comparison(old(p)@.toks, old(p)@.pos)),
)]
fn field_filter(p: &mut Parser<'_>) -> CompletedMarker {
    let m = p.start();
    field(p);
    let op = current(p);
    if matches!(op, K::WORD) {
        p.bump_as(K::LIKE_KW.raw());
        free_value(p);
    } else {
        p.bump();
        if matches!(op, K::EQ | K::NOT_EQ) {
            free_value(p);
        } else {
            compare_value(p);
        }
    }
    m.complete(p, K::FIELD_FILTER.raw())
}

/// The value of a free-text filter or after `=`, `!=` and `like`: a pattern, a string, a
/// regex or a parameter.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::value(old(p)@.toks, old(p)@.pos)),
)]
fn free_value(p: &mut Parser<'_>) {
    let k = current(p);
    if matches!(k, K::WORD) && reserved(p, 0).is_some() || !value_of(p, k) {
        p.expected(EXPECTED_VALUE);
    }
}

/// The value that starts with the current token, a `k`; whether one does. A word is no `and`,
/// `or` or `not`: the caller has checked.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        k.code() < K::EOF.code() ==> old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, k),
        k == K::WORD ==> old(p)@.cut() || !g::reserved(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        r == (k == K::WORD || k == K::PATTERN || k == K::TAG_TOKEN || k == K::NUMBER_TOKEN || k
            == K::STRING_TOKEN || k == K::SLASH || k == K::QUESTION || k == K::QUESTION_L_BRACE),
        r ==> eats(final(p)@, old(p)@, g::value(old(p)@.toks, old(p)@.pos)),
        !r ==> final(p)@ == old(p)@,
)]
fn value_of(p: &mut Parser<'_>, k: K) -> bool {
    match k {
        K::STRING_TOKEN => wrap(p, K::STRING, K::STRING_TOKEN),
        K::SLASH => {
            regex(p);
        }
        K::QUESTION | K::QUESTION_L_BRACE => {
            parameter(p);
        }
        K::PATTERN | K::WORD | K::TAG_TOKEN | K::NUMBER_TOKEN => wrap(p, K::UNQUOTED_PATTERN, k),
        _ => return false,
    }
    true
}

/// The value after `<`, `<=`, `>` and `>=`: a number, a string or a parameter.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::bound(old(p)@.toks, old(p)@.pos)),
)]
fn compare_value(p: &mut Parser<'_>) {
    match current(p) {
        K::NUMBER_TOKEN => wrap(p, K::NUMBER, K::NUMBER_TOKEN),
        K::STRING_TOKEN => wrap(p, K::STRING, K::STRING_TOKEN),
        K::QUESTION | K::QUESTION_L_BRACE => {
            parameter(p);
        }
        _ => p.expected(EXPECTED_VALUE),
    }
}

/// `/pattern/flags`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::SLASH),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::regex(old(p)@.toks, old(p)@.pos)),
)]
fn regex(p: &mut Parser<'_>) -> CompletedMarker {
    let m = p.start();
    p.bump();
    // `/* ...` with no `*/` is read as a regular expression, which is not what was meant.
    let never_closed = if starts_comment(p.current_text()) {
        NEVER_CLOSED_COMMENT
    } else {
        NEVER_CLOSED_REGEX
    };
    if at(p, K::REGEX_PATTERN_TOKEN) {
        wrap(p, K::REGEX_PATTERN, K::REGEX_PATTERN_TOKEN);
    } else {
        p.expected(EXPECTED_REGEX);
    }
    if !eat(p, K::SLASH) {
        err(p, never_closed);
    } else if at(p, K::REGEX_FLAGS_TOKEN) {
        wrap(p, K::REGEX_FLAGS, K::REGEX_FLAGS_TOKEN);
    }
    m.complete(p, K::REGEX.raw())
}

/// `?name`, `?"quoted name"`, `?{name=default}`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.cut() || g::question(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::parameter(old(p)@.toks, old(p)@.pos)),
)]
fn parameter(p: &mut Parser<'_>) -> CompletedMarker {
    let m = p.start();
    let braced = at(p, K::QUESTION_L_BRACE);
    p.bump();
    // `?name` and `?"name"` touch the `?`.
    if !braced && !p.touches_previous() {
        p.expected(EXPECTED_NAME);
    } else {
        parameter_name(p, braced);
    }
    if braced {
        let default = p.start();
        expect_what(p, K::EQ, "`=` and a default value");
        match current(p) {
            K::STRING_TOKEN => wrap(p, K::STRING, K::STRING_TOKEN),
            K::WORD if reserved(p, 0).is_some() => p.expected(EXPECTED_VALUE),
            k @ (K::PATTERN | K::WORD | K::TAG_TOKEN | K::NUMBER_TOKEN) => {
                wrap(p, K::UNQUOTED_PATTERN, k);
            }
            _ => p.expected(EXPECTED_VALUE),
        }
        close(p, K::R_BRACE, MISSING_BRACE);
        default.complete(p, K::PARAMETER_DEFAULT.raw());
    }
    m.complete(p, K::QUERY_PARAMETER.raw())
}

/// The name after `?` or `?{`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(
            old(p)@,
            if g::parameter_name(old(p)@.toks, old(p)@.pos, braced) {
                Some(old(p)@.pos + 1)
            } else {
                None
            },
        ),
)]
fn parameter_name(p: &mut Parser<'_>, braced: bool) {
    match current(p) {
        K::STRING_TOKEN => wrap(p, K::STRING, K::STRING_TOKEN),
        K::PARAMETER_NAME_TOKEN => wrap(p, K::PARAMETER_NAME, K::PARAMETER_NAME_TOKEN),
        K::WORD if braced && reserved(p, 0).is_none() => wrap(p, K::PARAMETER_NAME, K::WORD),
        K::PATTERN if braced => wrap(p, K::PARAMETER_NAME, K::PATTERN),
        // A name written as an unquoted pattern: a tag is a word there.
        K::TAG_TOKEN if braced => wrap(p, K::PARAMETER_NAME, K::WORD),
        _ => p.expected(EXPECTED_NAME),
    }
}

// ---- Steps other than filters --------------------------------------------------------------

#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::assignment_at(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::expr(old(p)@.toks, old(p)@.pos + 2, false)),
    decreases old(p)@.left(), 1nat,
)]
fn assignment(p: &mut Parser<'_>) {
    let m = p.start();
    field(p);
    p.bump();
    if expr(p, false).is_none() {
        expected(p, EXPECTED_EXPR);
    }
    m.complete(p, K::ASSIGNMENT.raw());
}

#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::shorthand_at(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::call_step(old(p)@.toks, old(p)@.pos + 2)),
    decreases old(p)@.left(), 1nat,
)]
fn field_shorthand(p: &mut Parser<'_>) {
    let m = p.start();
    field(p);
    p.bump();
    call_step(p);
    m.complete(p, K::FIELD_SHORTHAND.raw());
}

/// A function call, or a negated one.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        moves(final(p)@, old(p)@, g::call_step(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 8nat,
)]
fn call_step(p: &mut Parser<'_>) {
    proof! {
        lemma_call_step(old(p)@.toks, old(p)@.pos);
    }
    if at(p, K::FUNCTION_NAME_TOKEN) {
        function_call(p);
    } else if negation(p) && matches!(kind(p, 1), K::FUNCTION_NAME_TOKEN) {
        negated_call(p);
    } else {
        p.expected(EXPECTED_CALL);
    }
}

#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos + 1, K::FUNCTION_NAME_TOKEN),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::call(old(p)@.toks, old(p)@.pos + 1)),
    decreases old(p)@.left(), 1nat,
)]
fn negated_call(p: &mut Parser<'_>) {
    let m = p.start();
    negation_token(p);
    function_call(p);
    m.complete(p, K::NEGATED_FUNCTION_CALL.raw());
}

#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::link_at(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        eats(
            final(p)@,
            old(p)@,
            if g::field(old(p)@.toks, old(p)@.pos + 2) {
                Some(old(p)@.pos + 3)
            } else {
                None
            },
        ),
)]
fn link_constraint(p: &mut Parser<'_>) {
    let m = p.start();
    field(p);
    p.bump();
    if field_at(p, 0) {
        field(p);
    } else {
        p.expected(EXPECTED_FIELD);
    }
    m.complete(p, K::LINK_CONSTRAINT.raw());
}

/// `case { branch (; branch)* ;? }`; an empty body parses.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::case(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 1nat,
)]
fn case_statement(p: &mut Parser<'_>) {
    proof! {
        reveal(g::case);
        reveal(g::branches);
    }
    if !p.enter() {
        return;
    }
    let m = p.start();
    p.bump_as(K::CASE_KW.raw());
    if expect_what(p, K::L_BRACE, "`{` after `case`") && !at(p, K::R_BRACE) {
        case_branches(p);
    }
    close(p, K::R_BRACE, MISSING_BRACE);
    p.exit();
    m.complete(p, K::CASE_STATEMENT.raw());
}

/// `branch (; branch)* ;?`, before the `}` of a `case`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        goes(
            final(p)@,
            old(p)@,
            g::then(old(p)@.toks, g::branches(old(p)@.toks, old(p)@.pos), K::R_BRACE),
            g::then(old(p)@.toks, Some(final(p)@.pos), K::R_BRACE),
        ),
    decreases old(p)@.left(), 14nat,
)]
fn case_branches(p: &mut Parser<'_>) {
    proof! {
        lemma_branches(p@.toks, p@.pos);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.left() <= old(p)@.left(),
        invariant_except_break
            goes(
                p@,
                old(p)@,
                g::then(old(p)@.toks, g::branches(old(p)@.toks, old(p)@.pos), K::R_BRACE),
                g::then(p@.toks, g::branches(p@.toks, p@.pos), K::R_BRACE),
            ),
        ensures
            goes(
                p@,
                old(p)@,
                g::then(old(p)@.toks, g::branches(old(p)@.toks, old(p)@.pos), K::R_BRACE),
                g::then(old(p)@.toks, Some(p@.pos), K::R_BRACE),
            ),
        decreases p@.left(),
    ))]
    loop {
        proof! {
            lemma_branches(p@.toks, p@.pos);
        }
        let branch = p.start();
        pipeline(p, false);
        branch.complete(p, K::CASE_BRANCH.raw());
        if !eat(p, K::SEMI) || at(p, K::R_BRACE) || p.at_eof() {
            break;
        }
    }
}

/// `field match { guard => pipeline; ... }`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::match_at(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::match_step(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 1nat,
)]
fn match_statement(p: &mut Parser<'_>) {
    proof! {
        lemma_match_step(old(p)@.toks, old(p)@.pos);
        lemma_no_arm(old(p)@.toks, old(p)@.pos + 3);
    }
    if !p.enter() {
        return;
    }
    let m = p.start();
    field(p);
    p.bump_as(K::MATCH_KW.raw());
    if expect_what(p, K::L_BRACE, "`{` after `match`") {
        // `x match { }`: one error, not a guard, a `=>` and a body missing.
        if matches!(current(p), K::R_BRACE) {
            expected(p, EXPECTED_BRANCH);
        } else {
            match_branches(p);
        }
    }
    close(p, K::R_BRACE, MISSING_BRACE);
    p.exit();
    m.complete(p, K::MATCH_STATEMENT.raw());
}

/// `branch (; branch)* ;?`, before the `}` of a `match`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        goes(
            final(p)@,
            old(p)@,
            g::then(old(p)@.toks, g::arms(old(p)@.toks, old(p)@.pos), K::R_BRACE),
            g::then(old(p)@.toks, Some(final(p)@.pos), K::R_BRACE),
        ),
    decreases old(p)@.left(), 15nat,
)]
fn match_branches(p: &mut Parser<'_>) {
    proof! {
        lemma_arms(p@.toks, p@.pos);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.left() <= old(p)@.left(),
        invariant_except_break
            goes(
                p@,
                old(p)@,
                g::then(old(p)@.toks, g::arms(old(p)@.toks, old(p)@.pos), K::R_BRACE),
                g::then(p@.toks, g::arms(p@.toks, p@.pos), K::R_BRACE),
            ),
        ensures
            goes(
                p@,
                old(p)@,
                g::then(old(p)@.toks, g::arms(old(p)@.toks, old(p)@.pos), K::R_BRACE),
                g::then(old(p)@.toks, Some(p@.pos), K::R_BRACE),
            ),
        decreases p@.left(),
    ))]
    loop {
        proof! {
            lemma_arms(p@.toks, p@.pos);
        }
        match_branch(p);
        if !eat(p, K::SEMI) || at(p, K::R_BRACE) || p.at_eof() {
            break;
        }
    }
}

/// `guard => pipeline`. A missing guard is the branch's one error: where the branch ends there
/// (`x match { ; }`) nothing more is read, and otherwise what follows is read as its body, with
/// no second error for the `=>` (`x match { a => b ; => c }`: the `=>` after `;` lexes as `=`).
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        moves(final(p)@, old(p)@, g::arm(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 14nat,
)]
fn match_branch(p: &mut Parser<'_>) {
    proof! {
        lemma_arm(old(p)@.toks, old(p)@.pos);
    }
    let m = p.start();
    let guard = match_guard(p);
    // Where the branch ends there is no `=>`: an end is another token.
    if !guard && ends(p) {
        m.complete(p, K::MATCH_BRANCH.raw());
        return;
    }
    if !eat(p, K::FAT_ARROW) && guard {
        expected(p, "`=>`");
        // `x match { a }`: no body either, and that is the same error.
        if ends(p) {
            m.complete(p, K::MATCH_BRANCH.raw());
            return;
        }
    }
    pipeline(p, false);
    m.complete(p, K::MATCH_BRANCH.raw());
}

/// Whether a match branch ends at the current token.
#[verus_spec(
    requires
        ready(*p),
)]
fn ends(p: &Parser<'_>) -> bool {
    p.at_eof() || closes(p)
}

/// The guard of a match branch: `*` and `**` (patterns), a string, a regex, a call, a parameter;
/// whether there was one.
#[inline(never)]
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::guard(old(p)@.toks, old(p)@.pos)),
        !r ==> final(p)@.fails(old(p)@),
    decreases old(p)@.left(), 9nat,
)]
fn match_guard(p: &mut Parser<'_>) -> bool {
    proof! {
        lemma_guard(old(p)@.toks, old(p)@.pos);
        lemma_boolean(old(p)@.toks, old(p)@.pos);
    }
    let k = current(p);
    if matches!(k, K::FUNCTION_NAME_TOKEN) {
        function_call(p);
        return true;
    }
    if negation(p) {
        call_step(p);
        return true;
    }
    if matches!(k, K::WORD) {
        if boolean_at(p, 0) {
            let keyword = boolean_kind(p);
            wrap(p, K::BOOLEAN, keyword);
            return true;
        }
        if reserved(p, 0).is_some() {
            p.expected(EXPECTED_VALUE);
            return false;
        }
    }
    let found = value_of(p, k);
    if !found {
        p.expected(EXPECTED_VALUE);
    }
    found
}

/// `$name(argument=value, ...)`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::saved_query(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 1nat,
)]
fn saved_query(p: &mut Parser<'_>) {
    proof! {
        lemma_saved_query(old(p)@.toks, old(p)@.pos);
    }
    if !p.enter() {
        return;
    }
    let m = p.start();
    p.bump();
    let touches = p.touches(0);
    let named = match current(p) {
        K::SAVED_QUERY_NAME_TOKEN => {
            wrap(p, K::SAVED_QUERY_NAME, K::SAVED_QUERY_NAME_TOKEN);
            true
        }
        K::STRING_TOKEN => {
            wrap(p, K::STRING, K::STRING_TOKEN);
            true
        }
        _ => {
            p.expected(EXPECTED_NAME);
            false
        }
    };
    // The `(` must touch the name: `$name (x)` is not a saved query.
    if if named { !touches } else { !p.at_eof() } {
        p.expected("`(` directly after the saved query name");
    }
    if expect_what(p, K::L_PAREN, "`(` after the saved query name") {
        if !at(p, K::R_PAREN) {
            saved_query_arguments(p);
        }
        close(p, K::R_PAREN, MISSING_PAREN);
    }
    p.exit();
    m.complete(p, K::SAVED_QUERY.raw());
}

/// `argument (, argument)*` of a saved query.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::named_values(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 13nat,
)]
fn saved_query_arguments(p: &mut Parser<'_>) {
    proof! {
        reveal(g::named_values);
        reveal(g::named_value);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.left() <= old(p)@.left(),
        invariant_except_break
            goes(
                p@,
                old(p)@,
                g::named_values(old(p)@.toks, old(p)@.pos),
                g::named_values(p@.toks, p@.pos),
            ),
        ensures
            p@.reads(old(p)@, g::named_values(old(p)@.toks, old(p)@.pos)),
        decreases p@.left(),
    ))]
    loop {
        proof! {
            reveal(g::named_values);
            reveal(g::named_value);
        }
        saved_query_argument(p);
        if !eat(p, K::COMMA) {
            break;
        }
    }
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        moves(final(p)@, old(p)@, g::named_value(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 12nat,
)]
fn saved_query_argument(p: &mut Parser<'_>) {
    proof! {
        lemma_named_value(old(p)@.toks, old(p)@.pos);
    }
    let m = p.start();
    match current(p) {
        K::STRING_TOKEN => wrap(p, K::STRING, K::STRING_TOKEN),
        K::WORD if reserved(p, 0).is_some() => p.expected(EXPECTED_ARGUMENT),
        K::PATTERN => wrap(p, K::ARGUMENT_NAME, K::PATTERN),
        // A name is an unquoted pattern (`user-name=x`), as a parameter's is.
        K::WORD | K::TAG_TOKEN | K::NUMBER_TOKEN => wrap(p, K::ARGUMENT_NAME, K::WORD),
        _ => p.expected(EXPECTED_ARGUMENT),
    }
    expect_what(p, K::EQ, "`=` after the argument name");
    let k = current(p);
    if matches!(k, K::L_BRACK) {
        array(p, K::ARRAY);
    } else if matches!(k, K::SLASH)
        || matches!(k, K::WORD) && reserved(p, 0).is_some()
        || !value_of(p, k)
    {
        p.expected(EXPECTED_VALUE);
    }
    m.complete(p, K::SAVED_QUERY_ARGUMENT.raw());
}

// ---- Function calls and expressions --------------------------------------------------------

#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::FUNCTION_NAME_TOKEN),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::call(old(p)@.toks, old(p)@.pos)),
        r is None ==> final(p)@.cut(),
    decreases old(p)@.left(), if old(p)@.live() { 1nat } else { 20nat },
)]
fn function_call(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    proof! {
        reveal(g::call);
        reveal(g::arguments);
    }
    if !p.enter() {
        return None;
    }
    let m = p.start();
    wrap(p, K::FUNCTION_NAME, K::FUNCTION_NAME_TOKEN);
    if eat(p, K::L_PAREN) {
        // `f( | ...` and `f(` at the end: no argument starts; it is the `)` that is missing.
        if !at(p, K::R_PAREN) {
            proof! {
                lemma_no_argument(p@.toks, p@.pos);
            }
            if !matches!(current(p), K::PIPE) && !p.at_eof() {
                argument_list(p);
            }
        }
        close_paren(p, true);
    } else {
        expected(p, "`(` after the function name");
    }
    p.exit();
    Some(m.complete(p, K::FUNCTION_CALL.raw()))
}

/// `argument (, argument)*`; at most one unnamed argument is a semantic check.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::arguments(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 11nat,
)]
fn argument_list(p: &mut Parser<'_>) {
    proof! {
        reveal(g::arguments);
        reveal(g::argument);
    }
    let m = p.start();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.left() <= old(p)@.left(),
        invariant_except_break
            goes(
                p@,
                old(p)@,
                g::arguments(old(p)@.toks, old(p)@.pos),
                g::arguments(p@.toks, p@.pos),
            ),
        ensures
            p@.reads(old(p)@, g::arguments(old(p)@.toks, old(p)@.pos)),
        decreases p@.left(),
    ))]
    loop {
        proof! {
            reveal(g::arguments);
            reveal(g::argument);
        }
        argument(p);
        if !eat(p, K::COMMA) {
            break;
        }
    }
    m.complete(p, K::ARGUMENT_LIST.raw());
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        moves(final(p)@, old(p)@, g::argument(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 10nat,
)]
fn argument(p: &mut Parser<'_>) {
    proof! {
        reveal(g::argument);
        reveal(g::expr);
    }
    let m = p.start();
    let named = argument_name(p);
    if expr(p, true).is_none() {
        expected(
            p,
            if named {
                EXPECTED_EXPR
            } else {
                EXPECTED_ARGUMENT
            },
        );
    }
    let node = if named {
        K::NAMED_ARGUMENT
    } else {
        K::ARGUMENT
    };
    m.complete(p, node.raw());
}

/// The `name =` of a named argument, if there is one: a field's name, which may be a tag or
/// start with a digit (`eval(#host = 1)`).
#[inline(never)]
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, Some(old(p)@.pos + if r { 2int } else { 0int })),
        final(p)@.left() <= old(p)@.left(),
        final(p)@.cut() || r == g::named(old(p)@.toks, old(p)@.pos),
)]
fn argument_name(p: &mut Parser<'_>) -> bool {
    let named = matches!(kind(p, 1), K::EQ)
        && match current(p) {
            K::WORD => reserved(p, 0).is_none() && !boolean_at(p, 0),
            K::STRING_TOKEN | K::TAG_TOKEN => true,
            // `5` names a field, `-5` and `5e+3` do not.
            K::NUMBER_TOKEN => !signed(p.nth_text(0)),
            _ => false,
        };
    if named {
        if at(p, K::STRING_TOKEN) {
            wrap(p, K::STRING, K::STRING_TOKEN);
        } else {
            wrap(p, K::ARGUMENT_NAME, K::WORD);
        }
        p.bump();
    }
    named
}

#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::attribute_at(p@.toks, p@.pos),
)]
fn attribute_at(p: &Parser<'_>) -> bool {
    plain_word(p, 0) && matches!(kind(p, 1), K::COLON)
}

/// The precedence level of the binary operator at the current token: 3 `* / %`, 2 `+ -`, 1 the
/// comparisons, else 0.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r != 0 ==> p@.live(),
        r <= 3,
        p@.cut() || (r == 3) == (g::on(p@.toks, p@.pos, K::STAR) || g::on(
            p@.toks,
            p@.pos,
            K::SLASH,
        ) || g::on(p@.toks, p@.pos, K::PERCENT)),
        p@.cut() || (r == 2) == (g::on(p@.toks, p@.pos, K::PLUS) || g::on(
            p@.toks,
            p@.pos,
            K::MINUS,
        )),
        p@.cut() || (r != 0) == g::operator(p@.toks, p@.pos),
)]
fn level(p: &Parser<'_>) -> u8 {
    match current(p) {
        K::STAR | K::SLASH | K::PERCENT => 3,
        K::PLUS | K::MINUS => 2,
        K::EQ_EQ | K::NOT_EQ | K::LT | K::LT_EQ | K::GT | K::GT_EQ | K::LT_EQ_GT => 1,
        _ => 0,
    }
}

/// An expression: binary operators (`== != < <= > >= <=>`, then `+ -`, then `* / %`) over unary
/// operands, and with `attributes` the `name: value` attributes after it (correlate()). The
/// frame of this rule is on the recursion path of every bracket: it stays small, and the rest
/// is in rules that do not recurse through it.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tries(final(p)@, old(p)@, g::expr(old(p)@.toks, old(p)@.pos, attributes), r is Some),
    decreases old(p)@.left(), 8nat,
)]
fn expr(p: &mut Parser<'_>, attributes: bool) -> Option<CompletedMarker> {
    proof! {
        reveal(g::expr);
        reveal(g::operations);
        reveal(g::attribute_list);
        reveal(g::operand);
    }
    let mut read = primary_expr(p)?;
    if level(p) != 0 {
        read = binary_rest(p, read);
    }
    if attributes && attribute_at(p) {
        read = attribute_rest(p, read);
    }
    Some(read)
}

/// The operators after `first`, as one flat node per run of one level, nested by precedence
/// (`a + b * c - d` is `a + (b * c) - d`). One frame whatever the operators: the open nodes
/// are on a heap stack, not in recursion.
#[inline(never)]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::operations(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() <= old(p)@.left(),
    decreases old(p)@.left(), 8nat,
)]
fn binary_rest(p: &mut Parser<'_>, first: CompletedMarker) -> CompletedMarker {
    proof! {
        reveal(g::operations);
        reveal(g::operand);
    }
    let mut open: Vec<(u8, Marker)> = Vec::new();
    let mut cur = first;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.left() <= old(p)@.left(),
        invariant_except_break
            goes(
                p@,
                old(p)@,
                g::operations(old(p)@.toks, old(p)@.pos),
                g::operations(p@.toks, p@.pos),
            ),
        ensures
            p@.reads(old(p)@, g::operations(old(p)@.toks, old(p)@.pos)),
        decreases p@.left(),
    ))]
    loop {
        proof! {
            reveal(g::operations);
            reveal(g::operand);
        }
        let lvl = level(p);
        // A looser operator ends the tighter runs before it.
        cur = close_runs(p, &mut open, cur, lvl);
        if lvl == 0 {
            break;
        }
        if innermost(&open) != lvl {
            open.push((lvl, cur.precede(p)));
        }
        p.bump();
        match primary_expr(p) {
            Some(operand) => cur = operand,
            None => {
                expected(p, EXPECTED_EXPR);
                break;
            }
        }
    }
    close_runs(p, &mut open, cur, 0)
}

/// The level of the innermost open run; 0 when none is.
#[verus_verify]
fn innermost(open: &[(u8, Marker)]) -> u8 {
    if open.is_empty() {
        0
    } else {
        open[open.len() - 1].0
    }
}

/// Closes the runs of `open` tighter than `level`; the last node read, which was `cur`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@ == old(p)@,
)]
fn close_runs(
    p: &mut Parser<'_>,
    open: &mut Vec<(u8, Marker)>,
    cur: CompletedMarker,
    level: u8,
) -> CompletedMarker {
    let mut cur = cur;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@ == old(p)@,
        decreases open@.len(),
    ))]
    while innermost(open) > level {
        let Some((_, m)) = open.pop() else {
            break;
        };
        cur = m.complete(p, K::BINARY_EXPRESSION.raw());
    }
    cur
}

/// The `name: value` attributes after `first`.
#[inline(never)]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::attribute_list(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() <= old(p)@.left(),
    decreases old(p)@.left(), 9nat,
)]
fn attribute_rest(p: &mut Parser<'_>, first: CompletedMarker) -> CompletedMarker {
    proof! {
        reveal(g::attribute_list);
        reveal(g::expr);
    }
    let m = first.precede(p);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.left() <= old(p)@.left(),
            goes(
                p@,
                old(p)@,
                g::attribute_list(old(p)@.toks, old(p)@.pos),
                g::attribute_list(p@.toks, p@.pos),
            ),
        decreases p@.left(),
    ))]
    while attribute_at(p) {
        proof! {
            reveal(g::attribute_list);
            reveal(g::expr);
        }
        let attr = p.start();
        wrap(p, K::IDENTIFIER, K::WORD);
        p.bump();
        if expr(p, false).is_none() {
            expected(p, EXPECTED_EXPR);
        }
        attr.complete(p, K::EXPRESSION_ATTRIBUTE.raw());
    }
    m.complete(p, K::ATTRIBUTED_EXPRESSION.raw())
}

/// A unary operator (`-`, `!`) and its operand, or a primary expression. The recursive arms
/// only: the frame of a rule on the recursion path stays small, which is what a 1 MB stack
/// holds 1,000 levels of.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tries(final(p)@, old(p)@, g::operand(old(p)@.toks, old(p)@.pos), r is Some),
    decreases old(p)@.left(), 7nat,
)]
fn primary_expr(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    proof! {
        reveal(g::operand);
        reveal(g::call);
        reveal(g::expr);
        reveal(g::subquery);
        reveal(g::array);
    }
    match current(p) {
        K::L_PAREN => paren_expr(p),
        K::L_BRACE => subquery(p),
        K::FUNCTION_NAME_TOKEN => function_call(p),
        K::L_BRACK => array(p, K::ARRAY),
        K::MINUS | K::BANG => Some(unary_expr(p)),
        K::WORD if named_subquery_at(p) => Some(named_subquery(p)),
        _ => leaf_expr(p),
    }
}

#[inline(never)]
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::named_subquery_at(p@.toks, p@.pos),
)]
fn named_subquery_at(p: &Parser<'_>) -> bool {
    matches!(kind(p, 1), K::COLON)
        && matches!(kind(p, 2), K::L_BRACE)
        && plain_word(p, 0)
        && !boolean_at(p, 0)
}

/// `-` or `!` at the current token.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::sign(p@.toks, p@.pos),
)]
fn sign_at(p: &Parser<'_>) -> bool {
    matches!(current(p), K::MINUS | K::BANG)
}

/// `-x` or `!x`: the operand is a primary expression.
#[inline(never)]
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::sign(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::operand(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 1nat,
)]
fn unary_expr(p: &mut Parser<'_>) -> CompletedMarker {
    proof! {
        reveal(g::operand);
        reveal(g::call);
        reveal(g::expr);
        reveal(g::subquery);
        reveal(g::array);
    }
    let m = p.start();
    p.bump();
    // The operand is not itself unary (`- - x` is an error): one error, then the operators
    // and the operand are read into this node, so `x := !!a` is not a second error too.
    if sign_at(p) {
        expected(p, EXPECTED_EXPR);
        proof_decl! { let ghost stacked = p@; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ready(*p),
                p@.follows(stacked),
                p@.level(stacked),
                p@.left() <= stacked.left(),
            decreases p@.left(),
        ))]
        while sign_at(p) {
            p.bump();
        }
        primary_expr(p);
    } else if primary_expr(p).is_none() {
        expected(p, EXPECTED_EXPR);
    }
    m.complete(p, K::UNARY_EXPRESSION.raw())
}

/// An expression with no nested rule inside.
#[inline(never)]
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        tries(
            final(p)@,
            old(p)@,
            if g::question(old(p)@.toks, old(p)@.pos) {
                g::parameter(old(p)@.toks, old(p)@.pos)
            } else if g::on(old(p)@.toks, old(p)@.pos, K::STRING_TOKEN) || g::pattern(
                old(p)@.toks,
                old(p)@.pos,
            ) {
                Some(old(p)@.pos + 1)
            } else {
                None
            },
            r is Some,
        ),
)]
fn leaf_expr(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    proof! {
        lemma_boolean(old(p)@.toks, old(p)@.pos);
    }
    Some(match current(p) {
        K::QUESTION | K::QUESTION_L_BRACE => parameter(p),
        K::NUMBER_TOKEN => node_of(p, K::NUMBER, K::NUMBER_TOKEN),
        K::STRING_TOKEN => node_of(p, K::STRING, K::STRING_TOKEN),
        K::TAG_TOKEN => node_of(p, K::TAG, K::TAG_TOKEN),
        K::PATTERN => node_of(p, K::UNQUOTED_PATTERN, K::PATTERN),
        K::WORD if boolean_at(p, 0) => {
            let keyword = boolean_kind(p);
            node_of(p, K::BOOLEAN, keyword)
        }
        K::WORD if reserved(p, 0).is_some() => return None,
        K::WORD => node_of(p, K::FIELD_NAME, K::WORD),
        _ => return None,
    })
}

/// `( expression )`.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN),
    ensures
        ready(*final(p)),
        tries(final(p)@, old(p)@, g::operand(old(p)@.toks, old(p)@.pos), r is Some),
    decreases old(p)@.left(), 1nat,
)]
fn paren_expr(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    proof! {
        reveal(g::operand);
        reveal(g::call);
        reveal(g::expr);
        reveal(g::subquery);
        reveal(g::array);
    }
    if !p.enter() {
        return None;
    }
    let m = p.start();
    p.bump();
    if expr(p, true).is_none() {
        expected(p, EXPECTED_EXPR);
    }
    close_paren(p, false);
    p.exit();
    Some(m.complete(p, K::PARENTHESIZED_EXPRESSION.raw()))
}

/// `{ pipeline? }`.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::L_BRACE),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::subquery(old(p)@.toks, old(p)@.pos)),
        r is None ==> final(p)@.cut(),
    decreases old(p)@.left(), if old(p)@.live() { 1nat } else { 20nat },
)]
fn subquery(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    proof! {
        lemma_subquery(old(p)@.toks, old(p)@.pos);
    }
    if !p.enter() {
        return None;
    }
    let m = p.start();
    p.bump();
    if !at(p, K::R_BRACE) {
        pipeline_in(p, false, true);
    }
    close(p, K::R_BRACE, MISSING_BRACE);
    p.exit();
    Some(m.complete(p, K::SUBQUERY.raw()))
}

/// `name: { ... }` (correlate()).
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::named_subquery_at(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::subquery(old(p)@.toks, old(p)@.pos + 2)),
    decreases old(p)@.left(), 1nat,
)]
fn named_subquery(p: &mut Parser<'_>) -> CompletedMarker {
    let m = p.start();
    wrap(p, K::IDENTIFIER, K::WORD);
    p.bump();
    subquery(p);
    m.complete(p, K::NAMED_SUBQUERY.raw())
}

/// `[ element (, element)* ]`: an array in an expression (`node` = `ARRAY`) or a stats
/// shorthand step (`STATS_SHORTHAND`). An element is an assignment or an expression.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::L_BRACK),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::array(old(p)@.toks, old(p)@.pos)),
        r is None ==> final(p)@.cut(),
    decreases old(p)@.left(), 1nat,
)]
fn array(p: &mut Parser<'_>, node: K) -> Option<CompletedMarker> {
    proof! {
        reveal(g::array);
        reveal(g::elements);
    }
    if !p.enter() {
        return None;
    }
    let m = p.start();
    p.bump();
    if !at(p, K::R_BRACK) {
        elements(p);
    }
    close(p, K::R_BRACK, MISSING_BRACK);
    p.exit();
    Some(m.complete(p, node.raw()))
}

/// `element (, element)*`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::elements(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 11nat,
)]
fn elements(p: &mut Parser<'_>) {
    proof! {
        lemma_elements(p@.toks, p@.pos);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.left() <= old(p)@.left(),
        invariant_except_break
            goes(
                p@,
                old(p)@,
                g::elements(old(p)@.toks, old(p)@.pos),
                g::elements(p@.toks, p@.pos),
            ),
        ensures
            p@.reads(old(p)@, g::elements(old(p)@.toks, old(p)@.pos)),
        decreases p@.left(),
    ))]
    loop {
        proof! {
            lemma_elements(p@.toks, p@.pos);
        }
        if assign_at(p) {
            assigned_call(p);
        } else if expr(p, true).is_none() {
            expected(p, EXPECTED_EXPR);
        }
        if !eat(p, K::COMMA) {
            break;
        }
    }
}

/// `field := call`: what an array element may assign. Another value is an error, and still read
/// as an expression, so that the tree has it.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::assignment_at(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::assigned_call(old(p)@.toks, old(p)@.pos + 2)),
    decreases old(p)@.left(), 1nat,
)]
fn assigned_call(p: &mut Parser<'_>) {
    let m = p.start();
    field(p);
    p.bump();
    called(p);
    m.complete(p, K::ASSIGNMENT.raw());
}

/// The call an array element assigns, or an error and the expression in its place.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        moves(final(p)@, old(p)@, g::assigned_call(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 9nat,
)]
fn called(p: &mut Parser<'_>) {
    proof! {
        lemma_assigned_call(p@.toks, p@.pos);
    }
    if at(p, K::FUNCTION_NAME_TOKEN) {
        function_call(p);
    } else {
        advice(p, ASSIGNED_NO_CALL);
        expr(p, false);
    }
}

/// A node that wraps the current token, as a completed marker.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.steps(old(p)@),
)]
fn node_of(p: &mut Parser<'_>, node: K, token: K) -> CompletedMarker {
    let m = p.start();
    p.bump_as(token.raw());
    m.complete(p, node.raw())
}

// The contract: what the code above is proved against, with `crate::grammar`. Ghost only, erased
// from a normal build.
verus! {

broadcast use group_follows;

/// The lexemes of `source`: what `lexemes` returns.
pub uninterp spec fn lexemes_of(source: Seq<char>) -> Seq<Lexeme>;

/// What the errors of `parse` say of the tokens `t`.
spec fn verdict(parse: Parse, t: Seq<Tok>) -> bool {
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
    p.wf() && p@.eof.0 == K::EOF.code() && lexed(p@.toks)
}

/// `new` is what the parser is after reading a rule from `old`, which ends at
/// `end`, and it has consumed a token.
spec fn eats(new: Cursor, old: Cursor, end: Option<int>) -> bool {
    &&& new.reads(old, end)
    &&& old.live() ==> new.left() < old.left()
}

/// As `eats`, but a rule that fails may have consumed nothing.
spec fn moves(new: Cursor, old: Cursor, end: Option<int>) -> bool {
    &&& new.reads(old, end)
    &&& end is Some ==> new.cut() || new.pos > old.pos
    &&& new.left() <= old.left()
}

/// `eats` for a rule that says whether it starts at `old` (`some`): where it
/// does not, nothing is consumed and no error recorded.
spec fn tries(new: Cursor, old: Cursor, end: Option<int>, some: bool) -> bool {
    if some {
        eats(new, old, end) && old.live()
    } else {
        &&& new.follows(old)
        &&& new.level(old)
        &&& new.left() <= old.left()
        &&& new.cut() || new.pos == old.pos && new.errors == old.errors && end is None
    }
}

/// A loop on its way from `old`, at `new`: what it reads as a `whole` is what
/// is left to read, or it has failed.
spec fn goes(new: Cursor, old: Cursor, whole: Option<int>, rest: Option<int>) -> bool {
    &&& new.follows(old)
    &&& new.level(old)
    &&& new.cut() || if new.errors == old.errors {
        whole == rest
    } else {
        new.errors.len() > old.errors.len() && whole is None
    }
}

/// What [`classify`] answers.
spec fn next(t: Seq<Tok>, i: int, prev: Option<Step>) -> Next {
    if g::assigns(t, i, prev) {
        Next::Assignment
    } else if g::on(t, i, K::FUNCTION_NAME_TOKEN) {
        Next::Call
    } else if g::on(t, i, K::L_BRACK) {
        Next::Stats
    } else if g::on(t, i, K::DOLLAR) {
        Next::Saved
    } else if g::negation(t, i) && g::on(t, i + 1, K::FUNCTION_NAME_TOKEN) {
        Next::Negated
    } else if g::word(t, i, "case"@) {
        Next::Case
    } else if g::shorthand_at(t, i) {
        Next::Shorthand
    } else if g::link_at(t, i) {
        Next::Link
    } else if g::match_at(t, i) {
        Next::Match
    } else {
        Next::Filter
    }
}

/// Two kinds with one number are one kind.
proof fn lemma_kinds()
    ensures
        forall|a: K, b: K| #[trigger] a.code() == #[trigger] b.code() ==> a == b,
{
}

/// A text is one of `and`, `or` and `not` at most.
proof fn lemma_reserved(text: Seq<char>)
    ensures
        !(g::is(text, "and"@) && g::is(text, "or"@)),
        !(g::is(text, "and"@) && g::is(text, "not"@)),
        !(g::is(text, "or"@) && g::is(text, "not"@)),
{
    reveal(g::is);
    reveal_strlit("and");
    reveal_strlit("or");
    reveal_strlit("not");
    let low = |s: Seq<char>| s.map_values(|c: char| g::lower(c));
    assert(low("and"@).len() == 3 && low("or"@).len() == 2 && low("not"@).len() == 3);
    assert(low("and"@)[0] == 'a' && low("not"@)[0] == 'n');
}

/// `match` is not `like`.
proof fn lemma_match_like()
    ensures
        "match"@ != "like"@,
{
    reveal_strlit("match");
    reveal_strlit("like");
}

/// `true` and `false` are no `and`, `or` or `not`.
proof fn lemma_boolean(t: Seq<Tok>, i: int)
    ensures
        g::boolean(t, i) ==> g::plain(t, i),
{
    reveal(g::is);
    reveal_strlit("and");
    reveal_strlit("or");
    reveal_strlit("not");
    reveal_strlit("true");
    reveal_strlit("false");
    let low = |s: Seq<char>| s.map_values(|c: char| g::lower(c));
    assert(low("true"@).len() == 4 && low("false"@).len() == 5);
    assert(low("and"@).len() == 3 && low("or"@).len() == 2 && low("not"@).len() == 3);
}

/// The rule `g::call_step`, with none of the rules it reads.
proof fn lemma_call_step(t: Seq<Tok>, i: int)
    ensures
        g::call_step(t, i) == if g::on(t, i, K::FUNCTION_NAME_TOKEN) {
            g::call(t, i)
        } else if g::negation(t, i) && g::on(t, i + 1, K::FUNCTION_NAME_TOKEN) {
            g::call(t, i + 1)
        } else {
            None
        },
{
    reveal(g::call_step);
    reveal(g::call);
}

/// The rule `g::guard`, as [`lemma_call_step`].
proof fn lemma_guard(t: Seq<Tok>, i: int)
    ensures
        g::guard(t, i) == if g::on(t, i, K::FUNCTION_NAME_TOKEN) {
            g::call(t, i)
        } else if g::negation(t, i) {
            g::call_step(t, i)
        } else {
            g::value(t, i)
        },
{
    reveal(g::guard);
    lemma_call_step(t, i);
    reveal(g::call_step);
}

/// The rule `g::arm`, as [`lemma_call_step`].
proof fn lemma_arm(t: Seq<Tok>, i: int)
    ensures
        g::arm(t, i) == match g::then(t, g::guard(t, i), K::FAT_ARROW) {
            Some(e) => if g::ahead(t, i, e) {
                g::pipeline(t, e, false)
            } else {
                None
            },
            None => None,
        },
{
    reveal(g::arm);
    reveal(g::guard);
    reveal(g::pipeline);
}

/// The rule `g::arms`, as [`lemma_call_step`], and that no arm starts at the end.
proof fn lemma_arms(t: Seq<Tok>, i: int)
    ensures
        g::arms(t, i) == match g::arm(t, i) {
            Some(e) => if g::on(t, e, K::SEMI) && g::ahead(t, i, e) {
                if g::on(t, e + 1, K::R_BRACE) {
                    Some(e + 1)
                } else {
                    g::arms(t, e + 1)
                }
            } else {
                Some(e)
            },
            None => None,
        },
        forall|j: int| j >= t.len() ==> #[trigger] g::arms(t, j) is None,
{
    reveal(g::arms);
    reveal(g::arm);
    assert forall|j: int| j >= t.len() implies #[trigger] g::arms(t, j) is None by {
        lemma_guard(t, j);
        lemma_arm(t, j);
    }
}

/// The rule `g::branches`, as [`lemma_arms`].
proof fn lemma_branches(t: Seq<Tok>, i: int)
    ensures
        g::branches(t, i) == match g::pipeline(t, i, false) {
            Some(e) => if g::on(t, e, K::SEMI) && g::ahead(t, i, e) {
                if g::on(t, e + 1, K::R_BRACE) {
                    Some(e + 1)
                } else {
                    g::branches(t, e + 1)
                }
            } else {
                Some(e)
            },
            None => None,
        },
        forall|j: int| j >= t.len() ==> #[trigger] g::branches(t, j) is None,
{
    reveal(g::branches);
    reveal(g::pipeline);
    reveal(g::stages);
    assert forall|j: int| j >= t.len() implies #[trigger] g::branches(t, j) is None by {
        assert(g::stages(t, j, false) is None);
        assert(g::pipeline(t, j, false) is None);
    }
}

/// The rule `g::elements`, as [`lemma_call_step`].
proof fn lemma_elements(t: Seq<Tok>, i: int)
    ensures
        g::elements(t, i) == {
            match (if g::assignment_at(t, i) {
                g::assigned_call(t, i + 2)
            } else {
                g::expr(t, i, true)
            }) {
                Some(e) => if g::on(t, e, K::COMMA) && g::ahead(t, i, e) {
                    g::elements(t, e + 1)
                } else {
                    Some(e)
                },
                None => None,
            }
        },
{
    reveal(g::elements);
    reveal(g::assigned_call);
    reveal(g::element);
    reveal(g::expr);
    assert(g::element(t, i) == if g::assignment_at(t, i) {
        g::assigned_call(t, i + 2)
    } else {
        g::expr(t, i, true)
    });
}

/// The rule `g::assigned_call`, as [`lemma_call_step`].
proof fn lemma_assigned_call(t: Seq<Tok>, i: int)
    ensures
        g::assigned_call(t, i) == if g::on(t, i, K::FUNCTION_NAME_TOKEN) {
            g::call(t, i)
        } else {
            None
        },
{
    reveal(g::assigned_call);
    reveal(g::call);
}

/// The rule `g::saved_query`, as [`lemma_call_step`].
proof fn lemma_saved_query(t: Seq<Tok>, i: int)
    ensures
        g::saved_query(t, i) == {
            if !(g::on(t, i + 1, K::SAVED_QUERY_NAME_TOKEN) || g::on(t, i + 1, K::STRING_TOKEN))
                || !touching(t, i + 1) || !g::on(t, i + 2, K::L_PAREN) || !(0 <= i) {
                None
            } else if g::on(t, i + 3, K::R_PAREN) {
                Some(i + 4)
            } else {
                g::then(t, g::named_values(t, i + 3), K::R_PAREN)
            }
        },
{
    reveal(g::saved_query);
    reveal(g::named_values);
}

/// The rule `g::subquery`, as [`lemma_call_step`].
proof fn lemma_subquery(t: Seq<Tok>, i: int)
    ensures
        g::subquery(t, i) == {
            if !(0 <= i < t.len()) {
                None
            } else if g::on(t, i + 1, K::R_BRACE) {
                Some(i + 2)
            } else {
                g::then(t, g::pipeline(t, i + 1, false), K::R_BRACE)
            }
        },
{
    reveal(g::subquery);
    reveal(g::pipeline);
}

/// The rule `g::named_value`, as [`lemma_call_step`].
proof fn lemma_named_value(t: Seq<Tok>, i: int)
    ensures
        g::named_value(t, i) == {
            if !(g::on(t, i, K::STRING_TOKEN) || g::pattern(t, i)) || !g::on(t, i + 1, K::EQ) {
                None
            } else if g::on(t, i + 2, K::L_BRACK) {
                g::array(t, i + 2)
            } else if g::on(t, i + 2, K::SLASH) {
                None
            } else {
                g::value(t, i + 2)
            }
        },
{
    reveal(g::named_value);
    reveal(g::array);
}

/// The rule `g::match_step`, as [`lemma_call_step`].
proof fn lemma_match_step(t: Seq<Tok>, i: int)
    ensures
        g::match_step(t, i) == {
            if g::on(t, i + 2, K::L_BRACE) && 0 <= i {
                g::then(t, g::arms(t, i + 3), K::R_BRACE)
            } else {
                None
            }
        },
{
    reveal(g::match_step);
    reveal(g::arms);
}

/// No arm starts at a `}`.
proof fn lemma_no_arm(t: Seq<Tok>, i: int)
    ensures
        g::on(t, i, K::R_BRACE) ==> g::arms(t, i) is None,
{
    lemma_arms(t, i);
    lemma_arm(t, i);
    lemma_guard(t, i);
}

/// No step starts at a `,`.
proof fn lemma_comma(t: Seq<Tok>, i: int, prev: Option<Step>)
    requires
        g::on(t, i, K::COMMA),
    ensures
        g::step(t, i, prev) is None,
{
    reveal(g::step);
    reveal(g::filter);
    reveal(g::call_step);
    reveal(g::case);
    reveal(g::match_step);
    reveal(g::saved_query);
    reveal(g::call);
    reveal(g::expr);
    reveal(g::array);
    reveal(g::ands);
    reveal(g::or_filter);
    reveal(g::ors);
    reveal(g::unary);
    reveal(g::primary);
    assert(g::primary(t, i) is None);
    assert(g::unary(t, i) is None);
    assert(g::or_filter(t, i) is None);
}

/// No argument starts at a `|` or at the end.
proof fn lemma_no_argument(t: Seq<Tok>, i: int)
    ensures
        i >= t.len() || g::on(t, i, K::PIPE) ==> g::arguments(t, i) is None,
{
    reveal(g::arguments);
    reveal(g::argument);
    reveal(g::expr);
    reveal(g::operations);
    reveal(g::attribute_list);
    reveal(g::operand);
    reveal(g::call);
    reveal(g::subquery);
    reveal(g::array);
    if i >= t.len() || g::on(t, i, K::PIPE) {
        assert(g::operand(t, i) is None);
        assert(g::expr(t, i, true) is None);
        assert(g::argument(t, i) is None);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// What the proof takes on trust of the text of a word: ASCII case alone folds, and each
    /// character that a field's name does not hold counts.
    #[test]
    fn the_trusted_reads_of_a_word_are_as_stated() {
        for (text, word, same) in [
            ("and", "and", true),
            ("AnD", "and", true),
            ("AND", "or", false),
            ("an", "and", false),
            ("and ", "and", false),
            ("", "or", false),
            // U+212A KELVIN SIGN and U+017F LONG S fold to ASCII letters in Unicode alone.
            ("\u{212a}", "k", false),
            ("\u{17f}", "s", false),
        ] {
            assert_eq!(is(text, word), same, "{text:?} {word:?}");
        }
        for (text, field) in [
            ("", true),
            ("a.b_c@d#e]", true),
            ("a[0]", false),
            ("a*", false),
            ("+a", false),
            ("a-b", false),
            ("a:b", false),
            ("a/b", false),
        ] {
            assert_eq!(patterned(text), !field, "{text:?}");
        }
        for (text, sign) in [("5", false), ("5e3.1", false), ("-5", true), ("5e+3", true)] {
            assert_eq!(signed(text), sign, "{text:?}");
        }
    }
}
