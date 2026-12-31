//! Falco's concrete syntax tree: a parser over [`opentide_parse`] that
//! follows `grammars/tree-sitter-opentide-falco/grammar.js` (libsinsp's
//! condition grammar), and what the editor reads from the tree: the field
//! names. The highlight captures are `highlight.rs`'s, handed out by the one
//! walk of `check.rs`.
//!
//! The tree recovers: its errors place the broken pieces for the editor. Its
//! verdict is libsinsp's (#1612): the parse also follows libsinsp's parser
//! (`userspace/libsinsp/filter/parser.cpp`) as far as its first failure, and
//! records it as a [`Refusal`], libsinsp's message at libsinsp's cursor, byte
//! for byte. The checks read the tree through the typed AST of
//! `falco.ungram` ([`crate::lower`]).
//!
//! `or` < `and` < `not`; a run of `and` (or `or`) is one flat node, so a
//! 20,000-term chain is not 20,000 levels deep.

#[cfg(verus_keep_ghost)]
use crate::expr::unescape_spec;
use crate::expr::unescape_str;
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::lexer::lex;
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use opentide_parse::{
    Grammar, Input, LastParse, Lexeme, Marker, Parse, Parser, TokenSet, build, debug_errors,
    debug_tree,
};
#[cfg(verus_keep_ghost)]
use opentide_parse::{
    Tok, eof_of, group_follows, kinds_of, lemma_tokens_in, limited, tiled, tokens_in, tokens_of,
    unread,
};
use rowan::{NodeOrToken, TextRange, TextSize};
#[cfg(verus_keep_ghost)]
use states::*;
use std::collections::BTreeSet;
use std::rc::Rc;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::encode_utf8;

/// `source`'s lexemes. Trusted to be a function of the text (`lexemes_of`); that
/// they tile it is what `lex` proves.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == lexemes_of(source@),
        tiled(r@, source.spec_bytes()),
)]
fn lexemes(source: &str) -> Vec<Lexeme> {
    lex(source)
}

/// Nesting deeper than this is one error. libsinsp's own limit is 100
/// frames of its descent ([`LIBSINSP_MAX_DEPTH`], a [`Refusal`]); the floor
/// every language keeps is `deep_queries`' `NESTING_CEILING`. A level of
/// parentheses is six frames of this descent (`group`, `expression`, the `or`
/// and `and` `chain`s, `unary`, `check`) and a transformer one (`call`,
/// `transformer_argument`); a level is at most four nodes of the tree (`m or
/// m and not (`: or, and, not, the parentheses), so the tree stays near 2,050
/// levels, under [`opentide_parse::MAX_TREE_DEPTH`].
#[verus_verify]
pub(crate) const MAX_DEPTH: u32 = 512;

/// libsinsp's `max_depth`: a frame of its descent at this depth fails.
#[verus_verify]
const LIBSINSP_MAX_DEPTH: u32 = 100;

#[verus_verify]
const UNEXPECTED: &str = "unexpected";

/// What ends a bare string: delimiters, `=`, quotes. A transformer's name
/// holds its `(`.
#[verus_spec(ensures forall|k: u16| #[trigger] VALUE_STOP@.contains(k) <==> k == K::LParen.code() || k == K::RParen.code() || k == K::Comma.code() || k == K::Eq.code() || k == K::QuotedString.code() || k == K::ErrorToken.code() || k == K::TransformerName.code())]
const VALUE_STOP: TokenSet = K::set(&[
    K::LParen,
    K::RParen,
    K::Comma,
    K::Eq,
    K::QuotedString,
    K::ErrorToken,
    K::TransformerName,
]);
/// What ends a field argument's value: brackets and quotes.
#[verus_spec(ensures forall|k: u16| #[trigger] ARGUMENT_STOP@.contains(k) <==> k == K::LBracket.code() || k == K::RBracket.code() || k == K::QuotedString.code() || k == K::ErrorToken.code())]
const ARGUMENT_STOP: TokenSet = K::set(&[K::LBracket, K::RBracket, K::QuotedString, K::ErrorToken]);
/// Where a broken condition in parentheses ends.
#[verus_spec(ensures true)]
const CLOSE: TokenSet = K::set(&[K::RParen]);
/// Where a broken item of a list ends.
#[verus_spec(ensures true)]
const ITEM_END: TokenSet = K::set(&[K::Comma, K::RParen]);
#[verus_spec(ensures true)]
const OPERAND_START: TokenSet =
    K::set(&[K::LParen, K::FieldName, K::TransformerName, K::Identifier]);

/// libsinsp's messages, word for word (`parser.cpp`).
mod says {
    use vstd::prelude::*;

    #[verus_verify]
    pub(super) const EMPTY: &str = "filter input string is empty";
    #[verus_verify]
    pub(super) const DEPTH: &str = "exceeded max depth limit of 100";
    #[verus_verify]
    pub(super) const UNBALANCED: &str = "parser fatal error: recursion is unbalanced";
    #[verus_verify]
    pub(super) const CHECK: &str = "expected a '(' token, a field check, or an identifier";
    #[verus_verify]
    pub(super) const AFTER_AND: &str = "expected blank or '(' after 'and'";
    #[verus_verify]
    pub(super) const AFTER_OR: &str = "expected blank or '(' after 'or'";
    #[verus_verify]
    pub(super) const CLOSE: &str = "expected a ')' token";
    #[verus_verify]
    pub(super) const CLOSE_TRANSFORMER: &str = "expected a ')' token closing the transformer";
    #[verus_verify]
    pub(super) const CLOSE_LIST: &str = "expected ')'";
    #[verus_verify]
    pub(super) const FIELD_ARGUMENT: &str =
        "expected a valid field argument: a quoted string or a bare string";
    #[verus_verify]
    pub(super) const CLOSE_ARGUMENT: &str = "expected a ']' token";
    #[verus_verify]
    pub(super) const TRANSFORMER_ARGUMENT: &str = "expected field transformer argument: field, transformer, quoted string, number, or transformer list";
    #[verus_verify]
    pub(super) const LIST_ARGUMENT: &str =
        "expected transformer list argument: field, transformer, quoted string, or number";
    #[verus_verify]
    pub(super) const OPERATOR: &str = "expected a valid check operator: one of 'exists', '<=', '<', '>=', '>', '==', '=', '!=', 'glob', 'iglob', 'contains', 'icontains', 'bcontains', 'startswith', 'bstartswith', 'endswith', 'regex', 'intersects', 'in', 'pmatch'";
    #[verus_verify]
    pub(super) const NUMBER: &str = concat!(
        "expected a number value or a field with a valid transformer: ",
        "'val', 'tolower', 'toupper', 'b64', 'basename', 'len', 'join', 'concat', 'getopt'"
    );
    #[verus_verify]
    pub(super) const STRING: &str = concat!(
        "expected a string value or a field with a valid transformer: ",
        "'val', 'tolower', 'toupper', 'b64', 'basename', 'len', 'join', 'concat', 'getopt'"
    );
    #[verus_verify]
    pub(super) const STRING_ITEM: &str = "expected a string value";
    #[verus_verify]
    pub(super) const LIST_OR_IDENTIFIER: &str = "expected a list or an identifier";
    #[verus_verify]
    pub(super) const LIST: &str = concat!(
        "expected a list, an identifier, or a field with a valid transformer: ",
        "'val', 'tolower', 'toupper', 'b64', 'basename', 'len', 'join', 'concat', 'getopt'"
    );
    #[verus_verify]
    pub(super) const VAL_FIELD: &str = "expected a field within 'val' transformer";
}

/// libsinsp's refusal of a text: its message and where its cursor stopped,
/// byte for byte (`parser::parse`'s `sinsp_exception` in libsinsp). The message is
/// written when it is read ([`Refusal::message`]): a parse alone allocates
/// none.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Refusal {
    said: Said,
    /// libsinsp's cursor: the byte offset where it stopped.
    pub(crate) offset: usize,
    /// Whether it is libsinsp's depth limit, which the grammar does not hold.
    deep: bool,
}

/// What libsinsp's message says.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Said {
    Words(&'static str),
    /// `unexpected token after 'tuned_rule_condition', ...`.
    Tuned,
    /// `unexpected token after '<last>', expecting 'or', 'and'`.
    Unexpected(Last),
    /// What `unescape_str` says of the quoted string at the range.
    Escape(TextRange),
}

impl Refusal {
    /// libsinsp's message, for the text `source` this refusal is of.
    pub(crate) fn message(&self, source: &str) -> String {
        match self.said {
            Said::Words(words) => words.to_owned(),
            Said::Tuned => {
                "unexpected token after 'tuned_rule_condition', expecting 'or', 'and'".to_owned()
            }
            Said::Unexpected(last) => format!(
                "unexpected token after '{}', expecting 'or', 'and'",
                last.text(source)
            ),
            Said::Escape(range) => unescape_str(piece(source, range).as_bytes())
                .err()
                .unwrap_or_default(),
        }
    }
}

/// `source[range]`, a token's range: char boundaries.
fn piece(source: &str, range: TextRange) -> &str {
    source
        .get(std::ops::Range::<usize>::from(range))
        .unwrap_or_default()
}

/// A tree, its parse, and libsinsp's refusal of the text, if it refuses it.
pub(crate) type Parsed = (SyntaxNode, Parse, Option<Refusal>);

#[cfg(test)]
thread_local! {
    /// The trees built on this thread: the work count of an analysis.
    pub(crate) static TREE_PARSES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The parse of `source`, shared by the highlighting and the fields of one
/// text (one parse per text, epic #1219): the last parse on this thread is
/// kept.
pub(crate) fn parse_memo(source: &str) -> Rc<Parsed> {
    thread_local! {
        static LAST: LastParse<Parsed> = const { LastParse::new() };
    }
    LAST.with(|last| last.get(source, parse))
}

/// The toolkit's settings for Falco's grammar.
#[verus_spec(ensures
    GRAMMAR.eof.0 == K::Eof.code(),
    unread(GRAMMAR) == g::unread(),
)]
pub(crate) const GRAMMAR: Grammar = Grammar {
    eof: K::Eof.raw(),
    error: K::Error.raw(),
    trivia: K::set(&[K::Whitespace]),
    max_depth: MAX_DEPTH,
};

/// Parses `source`, a rule's condition: one that starts with `and` or `or`
/// is a tuning's fragment, which libsinsp reads after the tuned rule's.
pub(crate) fn parse(source: &str) -> Parsed {
    parse_with(source, true)
}

/// Parses `source` as a condition of its own: a macro's, an exception's.
pub(crate) fn parse_plain(source: &str) -> Parsed {
    parse_with(source, false)
}

/// Parses the field or transformer that starts `source`, as libsinsp's
/// formatter reads an output's `%` token (`parse_field_or_transformer`,
/// partially): what follows it is left unread, plain tokens of the root.
pub(crate) fn parse_operand(source: &str) -> Parsed {
    parsed(read_operand(source))
}

/// [`parse_operand`]'s parse: it says whether a field or a transformer starts
/// `source`.
#[verus_spec(r => ensures verdict(r, g::operand(text_of(source)) is Some))]
fn read_operand(source: &str) -> (Parse, Option<Refusal>) {
    let grammar = GRAMMAR;
    let input = Input::new(source, lexemes(source), grammar);
    proof! {
        lemma_tokens_in(source@, lexemes_of(source@), g::unread());
    }
    let mut p = P::new(&input, source.as_bytes());
    let m = p.start();
    // `parse_field_or_transformer`'s own frame.
    p.frame(At::End);
    let first = start_of_current(&p) == 0;
    if first && at(&p, K::FieldName) {
        p.frame(At::TokenEnd);
        field(&mut p);
        p.leave();
    } else if first && at(&p, K::TransformerName) && !is_val(&p) {
        call(&mut p, Call::Check);
    } else {
        p.refuse(0, "unexpected token after '");
    }
    p.leave();
    proof_decl! { let ghost done = p; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            held(p),
            follows(p, done),
            cut(p) || failed(p) == failed(done),
        decreases p.tree@.left(),
    ))]
    while !p.tree.at_eof() {
        p.tree.bump();
    }
    p.complete(m, K::SourceFile);
    let refusal = p.refusal;
    (build(&input, p.tree.finish()), refusal)
}

fn parse_with(source: &str, tunes: bool) -> Parsed {
    #[cfg(test)]
    TREE_PARSES.set(TREE_PARSES.get() + 1);
    parsed(read(source, tunes))
}

fn parsed((parse, refusal): (Parse, Option<Refusal>)) -> Parsed {
    (SyntaxNode::new_root(parse.green.clone()), parse, refusal)
}

/// The parse of `source`: its errors and its refusal say whether libsinsp's
/// grammar accepts it, as a condition or, where it `tunes` a rule, as what
/// goes on from the tuned rule's.
#[verus_spec(r => ensures verdict(r, g::accepts(text_of(source), tunes)))]
fn read(source: &str, tunes: bool) -> (Parse, Option<Refusal>) {
    let grammar = GRAMMAR;
    let input = Input::new(source, lexemes(source), grammar);
    proof! {
        lemma_tokens_in(source@, lexemes_of(source@), g::unread());
    }
    let mut p = P::new(&input, source.as_bytes());
    source_file(&mut p, tunes);
    let refusal = p.refusal;
    (build(&input, p.tree.finish()), refusal)
}

/// `source`'s tree and its errors as text, for snapshots.
#[must_use]
pub fn debug_parse(source: &str) -> String {
    let (root, parse, _) = parse(source);
    let mut out = debug_tree(&root, K::name);
    let errors = debug_errors(&parse.errors, |k| K::from_raw(k).name());
    if !errors.is_empty() {
        out.push_str("errors:\n");
        out.push_str(&errors);
    }
    out
}

/// Where libsinsp's cursor is as a frame of its descent starts.
#[verus_verify]
#[derive(Clone, Copy)]
enum At {
    /// Past the blanks after the last token read.
    Cursor,
    /// At the end of the last token read.
    End,
    /// At the end of the current token, which the frame reads first.
    TokenEnd,
}

/// libsinsp's last token: a piece of the source, or a quoted string, which
/// libsinsp keeps unescaped.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Last {
    Plain(TextRange),
    Quoted(TextRange),
}

impl Last {
    /// The token's text, as libsinsp keeps it.
    fn text(self, source: &str) -> std::borrow::Cow<'_, str> {
        match self {
            Last::Plain(r) => piece(source, r).into(),
            Last::Quoted(r) => unescape_str(piece(source, r).as_bytes())
                .map(|b| String::from_utf8_lossy(&b).into_owned())
                .unwrap_or_default()
                .into(),
        }
    }
}

/// The grammar's parser, and what it follows of libsinsp's: the end of the
/// last token read (libsinsp's cursor before its blanks), its last token, the
/// depth of its descent, and the `(` open where a stray token is a missing
/// `)`. The first failure is the [`Refusal`].
#[verus_verify]
struct P<'i> {
    tree: Parser<'i>,
    refusal: Option<Refusal>,
    last: Last,
    end: usize,
    depth: u32,
    /// The frames libsinsp counts and never leaves: an empty list at the limit
    /// enters one for the first item it looks for, whose failure it catches.
    leaked: u32,
    groups: u32,
    /// Whether the last `or` chain ended with `or(...)`, after which
    /// libsinsp's `or` loop reads no `and`.
    or_paren: bool,
    /// Whether the text holds a vertical tab or a form feed, where
    /// libsinsp's cursor may stop short of a token.
    stops: bool,
    /// The text.
    bytes: &'i [u8],
}

/// libsinsp's `lex_blank`: space, tab, backspace, carriage return, line feed.
#[verus_spec(r => ensures r == g::blank(b))]
fn libsinsp_blank(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | 8 | b'\r' | b'\n')
}

/// POSIX `[[:space:]]`, which libsinsp's regexes read.
#[verus_spec(r => ensures r == g::posix(b))]
fn posix_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 11 | 12 | b'\r')
}

/// The byte at `at`.
#[verus_spec(r => ensures r == g::byte(bytes@, at as int))]
fn byte(bytes: &[u8], at: usize) -> Option<u8> {
    if at < bytes.len() {
        Some(bytes[at])
    } else {
        None
    }
}

/// The first vertical tab or form feed of `bytes[from..to]`.
#[verus_spec(r => ensures (r is Some) == g::stopped(bytes@, from as int, to as int))]
fn stop_in(bytes: &[u8], from: usize, to: usize) -> Option<usize> {
    let mut at = from;
    let end = if to < bytes.len() { to } else { bytes.len() };
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at,
            end == if to < bytes@.len() { to as int } else { bytes@.len() as int },
            forall|k: int| from <= k < at && k < bytes@.len() ==> !g::stop(#[trigger] bytes@[k]),
        decreases end - at,
    ))]
    while at < end {
        if matches!(bytes[at], 11 | 12) {
            proof! {
                reveal(g::stopped);
                assert(g::stop(bytes@[at as int]));
            }
            return Some(at);
        }
        at += 1;
    }
    proof! {
        reveal(g::stopped);
    }
    None
}

/// Past the POSIX spaces at `at`.
#[verus_spec(r => ensures r == g::past_posix(bytes@, at as int))]
fn past_posix(bytes: &[u8], at: usize) -> usize {
    proof! {
        reveal(g::past_posix);
    }
    let mut to = at;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            g::past_posix(bytes@, at as int) == g::past_posix(bytes@, to as int),
        decreases bytes@.len() - to,
    ))]
    while to < bytes.len() && posix_space(bytes[to]) {
        proof! {
            reveal(g::past_posix);
        }
        to += 1;
    }
    to
}

/// Past the backspaces at `at`: libsinsp's bare strings hold them, being no
/// POSIX space.
#[verus_spec(r =>
    ensures
        r == g::past_backspaces(bytes@, at as int),
        g::glued(bytes@, at as int, r as int),
        !g::stopped(bytes@, at as int, r as int),
        at <= r,
)]
fn past_backspaces(bytes: &[u8], at: usize) -> usize {
    proof! {
        reveal(g::past_backspaces);
        reveal(g::stopped);
        reveal(g::glued);
    }
    let mut to = at;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            g::past_backspaces(bytes@, at as int) == g::past_backspaces(bytes@, to as int),
            g::glued(bytes@, at as int, to as int),
            at <= to,
        decreases bytes@.len() - to,
    ))]
    while to < bytes.len() && bytes[to] == 8 {
        proof! {
            reveal(g::past_backspaces);
            reveal(g::glued);
        }
        to += 1;
    }
    to
}

/// Whether nothing but backspaces is in `bytes[from..to]`.
#[verus_spec(r => ensures r == g::glued(bytes@, from as int, to as int))]
fn glued(bytes: &[u8], from: usize, to: usize) -> bool {
    let mut at = from;
    proof! {
        reveal(g::glued);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at,
            from <= to ==> at <= to,
            g::glued(bytes@, from as int, at as int),
        decreases to - at,
    ))]
    while at < to {
        proof! {
            reveal(g::glued);
            if g::glued(bytes@, from as int, to as int) {
                assert(at < bytes@.len() && bytes@[at as int] == 8);
            }
        }
        if at >= bytes.len() || bytes[at] != 8 {
            return false;
        }
        at += 1;
    }
    proof! {
        reveal(g::glued);
    }
    from <= to
}

/// Whether there are blanks, and nothing else, in `bytes[from..to]`.
#[verus_spec(r => ensures r == g::blanks(bytes@, from as int, to as int))]
fn blanks(bytes: &[u8], from: usize, to: usize) -> bool {
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at,
            from <= to ==> at <= to,
            from == at || g::blanks(bytes@, from as int, at as int),
        decreases to - at,
    ))]
    while at < to {
        proof! {
            reveal(g::blanks);
            if g::blanks(bytes@, from as int, to as int) {
                assert(g::blank(bytes@[at as int]));
            }
        }
        if at >= bytes.len() || !libsinsp_blank(bytes[at]) {
            return false;
        }
        at += 1;
    }
    proof! {
        reveal(g::blanks);
    }
    from < to
}

/// Where `range` starts and ends. Trusted: Verus reads no `TextRange`.
#[verus_verify(external_body)]
#[verus_spec(r => ensures (r.0 as int, r.1 as int) == g::place(range))]
fn bounds(range: TextRange) -> (usize, usize) {
    (usize::from(range.start()), usize::from(range.end()))
}

/// The range of a message's token. Claims nothing: no proof reads a message.
#[verus_verify(external_body)]
fn range(start: usize, end: usize) -> TextRange {
    let size = |n| TextSize::try_from(n).unwrap_or_default();
    TextRange::new(size(start), size(end.max(start)))
}

#[verus_verify]
impl<'i> P<'i> {
    #[verus_spec(r =>
        requires
            eof_of(*input).0 == K::Eof.code(),
            lexed(tokens_of(*input)),
        ensures
            ready(r),
            !lost(r) || cut(r),
            text(r) == (g::Text { t: tokens_of(*input), b: bytes@ }),
            r.tree@.pos == 0,
    )]
    fn new(input: &'i Input<'i>, bytes: &'i [u8]) -> Self {
        proof! {
            reveal(g::stopped);
        }
        let stops = stop_in(bytes, 0, bytes.len()).is_some();
        P {
            tree: Parser::new(input),
            refusal: None,
            last: Last::Plain(range(0, 0)),
            end: 0,
            depth: 0,
            leaked: 0,
            groups: 0,
            or_paren: false,
            stops,
            bytes,
        }
    }

    #[verus_spec(
        requires
            held(*old(self)),
        ensures
            held(*final(self)),
            stepped(*final(self), *old(self)),
    )]
    fn bump(&mut self) {
        self.pass();
        self.tree.bump();
    }

    #[verus_spec(
        requires
            held(*old(self)),
        ensures
            held(*final(self)),
            stepped(*final(self), *old(self)),
    )]
    fn bump_as(&mut self, kind: K) {
        self.pass();
        self.tree.bump_as(kind.raw());
    }

    /// The current token is libsinsp's last.
    #[verus_spec(
        requires
            held(*old(self)),
        ensures
            final(self).tree == old(self).tree,
            final(self).refusal == old(self).refusal,
            final(self).depth == old(self).depth,
            final(self).stops == old(self).stops,
            final(self).bytes == old(self).bytes,
            cut(*old(self)) || old(self).tree@.pos == old(self).tree@.toks.len()
                || final(self).end == g::end(text(*old(self)), old(self).tree@.pos),
    )]
    fn pass(&mut self) {
        if let Some(r) = self.tree.current_range() {
            self.end = bounds(r).1;
            self.last = Last::Plain(r);
        }
    }

    #[verus_spec(r =>
        requires
            held(*old(self)),
            kind.code() < K::Eof.code(),
        ensures
            held(*final(self)),
            r ==> old(self).tree@.live() && stepped(*final(self), *old(self)) && g::on(
                text(*old(self)),
                old(self).tree@.pos,
                kind,
            ),
            !r ==> quiet(*final(self), *old(self)) && (cut(*final(self)) || !g::on(
                text(*old(self)),
                old(self).tree@.pos,
                kind,
            )),
    )]
    fn eat(&mut self, kind: K) -> bool {
        // `at` records what the parser looked for (the error's expected set).
        if !self.tree.at(kind.raw()) {
            return false;
        }
        self.bump();
        true
    }

    #[verus_spec(
        requires
            held(*old(self)),
        ensures
            held(*final(self)),
            quiet(*final(self), *old(self)),
    )]
    fn start(&mut self) -> Marker {
        self.tree.start()
    }

    #[verus_spec(
        requires
            held(*old(self)),
        ensures
            held(*final(self)),
            quiet(*final(self), *old(self)),
    )]
    fn complete(&mut self, m: Marker, kind: K) {
        m.complete(&mut self.tree, kind.raw());
    }

    #[verus_spec(
        requires
            held(*old(self)),
        ensures
            held(*final(self)),
            quiet(*final(self), *old(self)),
    )]
    fn abandon(&mut self, m: Marker) {
        m.abandon(&mut self.tree);
    }

    #[verus_spec(
        requires
            held(*old(self)),
        ensures
            held(*final(self)),
            fails(*final(self), *old(self)),
    )]
    fn error(&mut self, message: &str) {
        self.tree.error(message);
    }

    #[verus_spec(
        requires
            held(*old(self)),
        ensures
            held(*final(self)),
            fails(*final(self), *old(self)),
    )]
    fn err_recover(&mut self, message: &str, recovery: TokenSet) {
        self.tree.err_recover(message, recovery);
    }

    #[verus_spec(
        requires
            held(*old(self)),
        ensures
            held(*final(self)),
            fails(*final(self), *old(self)),
            old(self).tree@.live() ==> final(self).tree@.left() < old(self).tree@.left(),
    )]
    fn err_and_bump(&mut self, message: &str) {
        self.tree.err_and_bump(message);
    }

    /// libsinsp's cursor once its blanks are read.
    #[verus_spec(r => ensures true)]
    fn cursor(&self) -> usize {
        let mut at = self.end;
        #[cfg_attr(verus_keep_ghost, verus_spec(decreases self.bytes@.len() - at))]
        while at < self.bytes.len() && libsinsp_blank(self.bytes[at]) {
            at += 1;
        }
        at
    }

    /// Where libsinsp's cursor stops before the current token (or the end):
    /// at a vertical tab or a form feed, which its `lex_blank` does not read.
    #[verus_spec(r =>
        requires
            held(*self),
        ensures
            cut(*self) || (r is Some) == !reached(*self),
    )]
    fn blocked(&self) -> Option<usize> {
        if !self.stops {
            proof! {
                reveal(g::stopped);
            }
            return None;
        }
        stop_in(self.bytes, self.end, start_of_current(self))
    }

    /// Records `message` where libsinsp's cursor stops short of the current
    /// token: nothing lexes at a vertical tab or a form feed.
    #[verus_spec(
        requires
            held(*old(self)),
        ensures
            held(*final(self)),
            gated(*final(self), *old(self)),
    )]
    fn gate(&mut self, message: &'static str) {
        if let Some(here) = self.blocked() {
            self.refuse(here, message);
        }
    }

    /// [`Self::gate`] for a token where the condition could be complete:
    /// libsinsp's `and` and `or` loops and its `)` or end.
    #[verus_spec(
        requires
            held(*old(self)),
        ensures
            held(*final(self)),
            gated(*final(self), *old(self)),
    )]
    fn gate_stray(&mut self) {
        if self.blocked().is_some() {
            let end = self.end;
            self.stray(end);
        }
    }

    /// Records libsinsp's failure, unless it failed before.
    #[verus_spec(
        requires
            held(*old(self)),
        ensures
            held(*final(self)),
            refused(*final(self), *old(self)),
    )]
    fn refuse(&mut self, offset: usize, words: &'static str) {
        self.refuse_saying(offset, Said::Words(words));
    }

    #[verus_spec(
        requires
            held(*old(self)),
        ensures
            held(*final(self)),
            refused(*final(self), *old(self)),
    )]
    fn refuse_saying(&mut self, offset: usize, said: Said) {
        if self.refusal.is_none() {
            self.refusal = Some(Refusal {
                said,
                offset,
                deep: false,
            });
        }
    }

    /// Records that libsinsp's descent is too deep, unless it failed before: only
    /// where it is at the limit, or enters its last frame, or did so before
    /// and still counts it.
    #[verus_spec(
        requires
            sound(*old(self)),
            old(self).refusal is None ==> old(self).leaked > 0 || old(self).depth + 1
                >= LIBSINSP_MAX_DEPTH,
        ensures
            held(*final(self)),
            final(self).tree == old(self).tree,
            follows(*final(self), *old(self)),
            final(self).end == old(self).end,
            final(self).refusal is Some,
            cut(*final(self)) || failed(*old(self)),
    )]
    fn refuse_depth(&mut self, offset: usize, words: &'static str) {
        if self.refusal.is_none() {
            self.refusal = Some(Refusal {
                said: Said::Words(words),
                offset,
                deep: true,
            });
        }
    }

    /// A token where the condition is complete, at `at`: libsinsp reads on
    /// with `and` and `or` (a prefix of a word, then a blank or a `(`), then
    /// wants the `)` of the parentheses it is in, or the end of the text.
    #[verus_spec(
        requires
            held(*old(self)),
        ensures
            held(*final(self)),
            refused(*final(self), *old(self)),
    )]
    fn stray(&mut self, at: usize) {
        if self.refusal.is_some() {
            return;
        }
        let bytes = self.bytes;
        let mut at = at;
        #[cfg_attr(verus_keep_ghost, verus_spec(decreases bytes@.len() - at))]
        while at < bytes.len() && libsinsp_blank(bytes[at]) {
            at += 1;
        }
        if !self.or_paren && spells(bytes, at, "and") {
            self.refuse(at.saturating_add(3), says::AFTER_AND);
        } else if spells(bytes, at, "or") {
            self.refuse(at.saturating_add(2), says::AFTER_OR);
        } else if self.groups > 0 {
            self.refuse(at, says::CLOSE);
        } else if self.leaked > 0 {
            // `parse` looks at the depth `parse_or` leaves first.
            self.refuse(at, says::UNBALANCED);
        } else {
            let last = self.last;
            self.refuse_saying(at, Said::Unexpected(last));
        }
    }

    /// Enters a frame of libsinsp's descent (`depth_guard`), its cursor
    /// `at`, found only where the frame fails.
    #[verus_spec(
        requires
            held(*old(self)),
        ensures
            held(*final(self)),
            entered(*final(self), *old(self)),
    )]
    fn frame(&mut self, at: At) {
        self.depth = self.depth.saturating_add(1);
        if self.depth.saturating_add(self.leaked) >= LIBSINSP_MAX_DEPTH {
            let here = match at {
                At::Cursor => self.cursor(),
                At::End => self.end,
                At::TokenEnd => end_of_current(self),
            };
            self.refuse_depth(here, says::DEPTH);
        }
    }

    #[verus_spec(
        requires
            held(*old(self)),
        ensures
            held(*final(self)),
            left(*final(self), *old(self)),
    )]
    fn leave(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    /// A frame entered and left at once: libsinsp's attempt at a
    /// transformer (`try_parse_transformer_or_val`) where none stands.
    #[verus_spec(
        requires
            held(*old(self)),
        ensures
            held(*final(self)),
            quiet(*final(self), *old(self)),
    )]
    fn probe(&mut self) {
        self.frame(At::Cursor);
        self.leave();
    }
}

/// Whether `bytes` go on with `word` at `at`. Claims nothing: it picks a message.
#[verus_verify(external_body)]
fn spells(bytes: &[u8], at: usize, word: &str) -> bool {
    bytes
        .get(at..)
        .is_some_and(|rest| rest.starts_with(word.as_bytes()))
}

/// Whether the current token is the word `text`.
#[verus_spec(r =>
    requires
        held(*p),
    ensures
        r ==> p.tree@.live(),
        cut(*p) || r == g::word(text(*p), p.tree@.pos, says@),
)]
fn word(p: &P<'_>, says: &str) -> bool {
    at(p, K::Identifier) && p.tree.nth_text(0) == says
}

/// Whether the current token is a `kind`.
#[verus_spec(r =>
    requires
        held(*p),
        kind.code() < K::Eof.code(),
    ensures
        r ==> p.tree@.live() && g::on(text(*p), p.tree@.pos, kind),
        cut(*p) || r == g::on(text(*p), p.tree@.pos, kind),
)]
fn at(p: &P<'_>, kind: K) -> bool {
    p.tree.nth(0).0 == kind.raw().0
}

/// The start of the current token (the end of the text at its end).
#[verus_spec(r =>
    requires
        sound(*p),
    ensures
        cut(*p) || r == g::start(text(*p), p.tree@.pos),
)]
fn start_of_current(p: &P<'_>) -> usize {
    match p.tree.current_range() {
        Some(r) => bounds(r).0,
        None => p.bytes.len(),
    }
}

/// The end of the current token, which the caller is about to consume.
#[verus_spec(r =>
    requires
        sound(*p),
    ensures
        cut(*p) || r == g::end(text(*p), p.tree@.pos),
)]
fn end_of_current(p: &P<'_>) -> usize {
    match p.tree.current_range() {
        Some(r) => bounds(r).1,
        None => p.bytes.len(),
    }
}

/// Where the current token starts and ends.
#[verus_spec(r =>
    requires
        sound(*p),
    ensures
        cut(*p) || r.0 == g::start(text(*p), p.tree@.pos) && r.1 == g::end(text(*p), p.tree@.pos),
)]
fn extent_of_current(p: &P<'_>) -> (usize, usize) {
    match p.tree.current_range() {
        Some(r) => bounds(r),
        None => (p.bytes.len(), p.bytes.len()),
    }
}

/// The byte after the current token.
#[verus_spec(r =>
    requires
        sound(*p),
    ensures
        cut(*p) || r == g::byte(p.bytes@, g::end(text(*p), p.tree@.pos)),
)]
fn byte_after(p: &P<'_>) -> Option<u8> {
    byte(p.bytes, end_of_current(p))
}

/// Whether the current token starts at `end`.
#[verus_spec(r =>
    requires
        held(*p),
    ensures
        cut(*p) || r == (p.tree@.pos < p.tree@.toks.len() && g::start(text(*p), p.tree@.pos)
            == end),
)]
fn touches(p: &P<'_>, end: usize) -> bool {
    match p.tree.current_range() {
        Some(r) => bounds(r).0 == end,
        None => false,
    }
}

/// Whether the current token is `kind` and starts at `end`: libsinsp reads
/// `[` and the operator's second `=` only when nothing comes between.
#[verus_spec(r =>
    requires
        held(*p),
        kind.code() < K::Eof.code(),
    ensures
        r ==> p.tree@.live(),
        cut(*p) || r == (g::on(text(*p), p.tree@.pos, kind) && g::start(text(*p), p.tree@.pos)
            == end),
)]
fn adjacent(p: &P<'_>, end: usize, kind: K) -> bool {
    at(p, kind) && touches(p, end)
}

/// Whether a `kind` touches the end of the current token.
#[verus_spec(r =>
    requires
        held(*p),
        kind.code() < K::Eof.code(),
    ensures
        cut(*p) || r == (p.tree@.pos < p.tree@.toks.len() && g::touched(
            text(*p),
            p.tree@.pos,
            kind,
        )),
)]
fn touched_by(p: &P<'_>, kind: K) -> bool {
    p.tree.nth(1).0 == kind.raw().0
        && match (p.tree.current_range(), p.tree.nth_range(1)) {
            (Some(this), Some(next)) => bounds(next).0 == bounds(this).1,
            _ => false,
        }
}

/// Why libsinsp refuses the escapes of the quoted string `text`, if it does.
#[verus_spec(r => ensures (r is Some) == (unescape_spec(encode_utf8(text@)) is None))]
fn refused_escape(text: &str) -> Option<String> {
    let bytes = text.as_bytes();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@ == encode_utf8(text@),
            at <= bytes@.len(),
            forall|k: int| 0 <= k < at ==> #[trigger] bytes@[k] != 0x5c,
        decreases bytes@.len() - at,
    ))]
    while at < bytes.len() {
        if bytes[at] == b'\\' {
            return unescape_str(bytes).err();
        }
        at += 1;
    }
    proof! {
        if bytes@.len() >= 2 {
            lemma_unescaped_plain(bytes@.subrange(1, bytes@.len() - 1), bytes@[0]);
        }
    }
    None
}

/// A quoted string, when the current token is one. libsinsp unescapes it as
/// it lexes it and refuses an escape it cannot read (`unescape_str`), with
/// its cursor past the string: that string is an error in the tree.
#[verus_spec(r =>
    requires
        held(*old(p)),
    ensures
        held(*final(p)),
        follows(*final(p), *old(p)),
        cut(*final(p)) || r == g::on(text(*old(p)), old(p).tree@.pos, K::QuotedString),
        !r ==> quiet(*final(p), *old(p)),
        r ==> if g::escapes(text(*old(p)), old(p).tree@.pos) {
            cut(*final(p)) || stepped(*final(p), *old(p))
        } else {
            cut(*final(p)) || failed(*final(p))
        },
)]
fn quoted(p: &mut P<'_>) -> bool {
    proof! {
        reveal(g::escapes);
    }
    if !p.tree.at(K::QuotedString.raw()) {
        return false;
    }
    let (start, end) = extent_of_current(p);
    let range = range(start, end);
    match refused_escape(p.tree.current_text()) {
        Some(message) => {
            p.refuse_saying(end, Said::Escape(range));
            p.end = end;
            p.err_and_bump(&message);
        }
        None => {
            p.bump();
            p.last = Last::Quoted(range);
        }
    }
    true
}

/// What precedes a condition: nothing, or a tuning's leading `and` or `or`,
/// which libsinsp reads after the tuned rule's condition
/// (`tuned_rule_condition and ...`).
#[verus_verify]
#[derive(Clone, Copy)]
enum Lead {
    None,
    And,
    Or,
}

/// The text: one condition. One that `tunes` a rule may start with the `and`
/// or the `or` that joins it to the tuned rule's.
#[verus_spec(
    requires
        ready(*old(p)),
        !lost(*old(p)) || cut(*old(p)),
        old(p).tree@.pos == 0,
    ensures
        held(*final(p)),
        cut(*final(p)) || failed(*final(p)) == !g::accepts(text(*old(p)), tunes),
)]
fn source_file(p: &mut P<'_>, tunes: bool) {
    proof! {
        reveal(g::accepts);
        reveal(g::leads);
        lemma_nothing(text(*p));
    }
    proof_decl! { let ghost begun = *p; }
    let m = p.start();
    let here = p.cursor();
    // A tuning's condition is a fragment that starts with `and` or `or`
    // and a blank or a `(`; `and` alone is a macro's name, as libsinsp reads
    // it.
    let led = tunes && leads(p);
    if led && p.blocked().is_some() {
        // libsinsp reads the tuned rule's condition, then stops at a space
        // its `lex_blank` does not read.
        p.refuse_saying(here, Said::Tuned);
    }
    if p.tree.at_eof() {
        // Blanks alone: libsinsp's `parse_check` finds nothing.
        p.refuse(
            here,
            if p.bytes.is_empty() {
                says::EMPTY
            } else {
                says::CHECK
            },
        );
    } else if led {
        let f = p.start();
        let joins = if word(p, "and") { Lead::And } else { Lead::Or };
        p.bump_as(if matches!(joins, Lead::And) {
            K::AndKw
        } else {
            K::OrKw
        });
        expression(p, joins);
        p.complete(f, K::AppendFragment);
    } else {
        expression(p, Lead::None);
    }
    // What follows a complete condition cannot continue it: skip a token, and
    // read on.
    if !p.tree.at_eof() || p.blocked().is_some() {
        let end = p.end;
        p.stray(end);
    }
    if p.leaked > 0 {
        let here = p.cursor();
        p.refuse_depth(here, says::UNBALANCED);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            held(*p),
            text(*p) == text(begun),
            p.tree@.live() ==> lost(*p),
            cut(*p) || failed(*p) == !g::accepts(text(begun), tunes),
        decreases p.tree@.left(),
    ))]
    while !p.tree.at_eof() {
        p.err_and_bump(UNEXPECTED);
        if p.tree.at_set(OPERAND_START) {
            expression(p, Lead::None);
        }
    }
    if tunes && !led && tuning(p) {
        // As above, at a space that is none of the lexer's.
        if let Some(first) = p.refusal {
            p.refusal = Some(Refusal {
                said: Said::Tuned,
                offset: here,
                deep: first.deep,
            });
        }
    }
    p.complete(m, K::SourceFile);
}

/// Whether the text starts with a tuning's `and` or `or`, after any space.
/// Claims nothing: it picks a message.
#[verus_verify(external_body)]
fn tuning(p: &P<'_>) -> bool {
    crate::loader::leading_bool_op(p.tree.source()).is_some()
}

/// Whether a tuning's `and` or `or` is next, a blank or a `(` right after it.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p.tree@.live(),
        cut(*p) || r == g::leads(text(*p), p.tree@.pos),
)]
fn leads(p: &P<'_>) -> bool {
    proof! {
        reveal(g::leads);
    }
    (word(p, "and") || word(p, "or"))
        && matches!(byte_after(p), Some(b) if libsinsp_blank(b) || b == b'(')
}

/// `parse_or`; after `lead`, the condition goes on from libsinsp's loop of
/// that keyword.
#[verus_spec(
    requires
        ready(*old(p)),
        led(*old(p), lead),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), or_from(text(*old(p)), old(p).tree@.pos, lead)),
    decreases old(p).tree@.left(), 10nat,
)]
fn expression(p: &mut P<'_>, lead: Lead) {
    proof_decl! {
        let ghost begun = *p;
        let ghost x = text(*p);
        let ghost whole = or_from(x, p.tree@.pos, lead);
    }
    p.frame(At::Cursor);
    let m = p.start();
    let mut paren = if matches!(lead, Lead::Or) {
        after_keyword(p, Lead::Or)
    } else {
        and_chain(p, lead);
        false
    };
    let mut many = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            x == text(begun),
            so_far(*p, begun, whole, g::ors(x, p.tree@.pos)),
            begun.tree@.left() == old(p).tree@.left(),
        decreases p.tree@.left(),
    ))]
    while word(p, "or") {
        p.gate_stray();
        p.bump_as(K::OrKw);
        paren = after_keyword(p, Lead::Or);
        many = true;
    }
    p.or_paren = paren;
    if many {
        p.complete(m, K::OrExpression);
    } else {
        p.abandon(m);
    }
    p.leave();
}

/// `parse_and`.
#[verus_spec(
    requires
        ready(*old(p)),
        led(*old(p), lead),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), and_from(text(*old(p)), old(p).tree@.pos, lead)),
    decreases old(p).tree@.left(), 8nat,
)]
fn and_chain(p: &mut P<'_>, lead: Lead) {
    proof_decl! {
        let ghost begun = *p;
        let ghost x = text(*p);
        let ghost whole = and_from(x, p.tree@.pos, lead);
    }
    p.frame(At::Cursor);
    let m = p.start();
    if matches!(lead, Lead::And) {
        after_keyword(p, Lead::And);
    } else {
        unary(p);
    }
    let mut many = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            x == text(begun),
            so_far(*p, begun, whole, g::ands(x, p.tree@.pos)),
            begun.tree@.left() == old(p).tree@.left(),
        decreases p.tree@.left(),
    ))]
    while word(p, "and") {
        p.gate_stray();
        p.bump_as(K::AndKw);
        after_keyword(p, Lead::And);
        many = true;
    }
    if many {
        p.complete(m, K::AndExpression);
    } else {
        p.abandon(m);
    }
    p.leave();
}

/// The operand after `and` or `or`, which libsinsp reads with a blank after
/// the keyword, or a `(` right after it: then the parentheses alone
/// (`parse_embedded_remainder`), not what follows them: whether it did.
#[verus_spec(
    requires
        ready(*old(p)),
        led(*old(p), kw),
        !(kw is None),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), if kw is Or {
            g::or_tail(text(*old(p)), old(p).tree@.pos - 1)
        } else {
            g::and_tail(text(*old(p)), old(p).tree@.pos - 1)
        }),
    decreases old(p).tree@.left(), if kw is Or { 9nat } else { 7nat },
)]
fn after_keyword(p: &mut P<'_>, kw: Lead) -> bool {
    proof! {
        reveal(g::blank_after);
    }
    let end = p.end;
    if !matches!(byte(p.bytes, end), Some(b) if libsinsp_blank(b)) {
        if adjacent(p, end, K::LParen) {
            embedded(p);
            return true;
        }
        p.refuse(
            end,
            if matches!(kw, Lead::And) {
                says::AFTER_AND
            } else {
                says::AFTER_OR
            },
        );
    }
    if matches!(kw, Lead::Or) {
        and_chain(p, Lead::None);
    } else {
        unary(p);
    }
    false
}

/// Whether the current token is the keyword `not`: libsinsp reads it with a
/// POSIX space or a `(` right after it, and as a macro's name otherwise (`a
/// and not` is `a and <the macro not>`).
#[verus_spec(r =>
    requires
        held(*p),
    ensures
        r ==> p.tree@.live(),
        cut(*p) || r == g::negates(text(*p), p.tree@.pos),
)]
fn not_keyword(p: &P<'_>) -> bool {
    proof! {
        reveal(g::negates);
    }
    word(p, "not")
        && (matches!(byte_after(p), Some(b) if posix_space(b)) || touched_by(p, K::LParen))
}

/// `parse_not`: `not` (any number) then a check, as one node; `not(` takes
/// the parentheses alone.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), g::not_expr(text(*old(p)), old(p).tree@.pos)),
    decreases old(p).tree@.left(), 6nat,
)]
fn unary(p: &mut P<'_>) {
    p.frame(At::Cursor);
    if p.blocked().is_some() || !not_keyword(p) {
        check(p);
        p.leave();
        return;
    }
    let m = p.start();
    negated(p);
    p.complete(m, K::NotExpression);
    p.leave();
}

/// The `not`s that start at the current token, and what they negate.
#[verus_spec(
    requires
        ready(*old(p)),
        lost(*old(p)) || g::negates(text(*old(p)), old(p).tree@.pos),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), g::negated(text(*old(p)), old(p).tree@.pos)),
    decreases old(p).tree@.left(), 5nat,
)]
fn negated(p: &mut P<'_>) {
    proof_decl! {
        let ghost begun = *p;
        let ghost x = text(*p);
        let ghost whole = g::negated(x, p.tree@.pos);
    }
    // `lex_not_blank` reads on where the last `not` and its spaces ended.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            held(*p),
            x == text(begun),
            begun == *old(p),
            whole == g::negated(x, begun.tree@.pos),
            follows(*p, begun),
        invariant_except_break
            lost(begun) || cut(*p) || !failed(*p) && level(*p, begun) && g::negates(x, p.tree@.pos)
                && whole == g::negated(x, p.tree@.pos),
        ensures
            held(*p),
            lost(begun) || cut(*p) || !failed(*p) && level(*p, begun) && whole == if !reached(*p) {
                None
            } else {
                g::check(x, p.tree@.pos)
            },
        decreases p.tree@.left(),
    ))]
    loop {
        proof! {
            reveal(g::negates);
        }
        p.bump_as(K::NotKw);
        if adjacent(p, p.end, K::LParen) {
            embedded(p);
            return;
        }
        // `lex_not_blank` reads the POSIX spaces after `not`.
        p.end = past_posix(p.bytes, p.end);
        if !(not_keyword(p) && start_of_current(p) == p.end) {
            break;
        }
    }
    check(p);
}

/// `parse_check`.
#[verus_spec(
    requires
        held(*old(p)),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), if reached(*old(p)) {
            g::check(text(*old(p)), old(p).tree@.pos)
        } else {
            None
        }),
    decreases old(p).tree@.left(), 4nat,
)]
fn check(p: &mut P<'_>) {
    p.frame(At::Cursor);
    p.gate(says::CHECK);
    if at(p, K::LParen) {
        embedded(p);
    } else if is_val(p) {
        // libsinsp reads `val` as a macro's name: the `(` is a stray
        // token.
        let start = start_of_current(p);
        let paren = end_of_current(p).saturating_sub(1);
        p.last = Last::Plain(range(start, paren));
        p.or_paren = false;
        p.stray(paren);
        comparison(p);
    } else if at(p, K::FieldName) || at(p, K::TransformerName) {
        comparison(p);
    } else if at(p, K::Identifier) {
        // A name alone is a macro (`and` and `or` too, where no operator can
        // follow a check).
        let m = p.start();
        p.bump();
        p.complete(m, K::MacroReference);
    } else {
        let here = p.cursor();
        p.refuse(here, says::CHECK);
        p.err_recover("expected a condition", CLOSE);
    }
    p.leave();
}

/// `parse_embedded_remainder` at a `(`: the group, read as one node.
#[verus_spec(
    requires
        held(*old(p)),
        old(p).tree@.live(),
        cut(*old(p)) || g::on(text(*old(p)), old(p).tree@.pos, K::LParen),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), g::group(text(*old(p)), old(p).tree@.pos)),
    decreases old(p).tree@.left(), 3nat,
)]
fn embedded(p: &mut P<'_>) {
    if !p.tree.enter() {
        return;
    }
    let m = p.start();
    p.bump();
    p.frame(At::End);
    p.groups = p.groups.saturating_add(1);
    expression(p, Lead::None);
    close(p);
    p.groups = p.groups.saturating_sub(1);
    p.leave();
    p.complete(m, K::ParenthesizedExpression);
    p.tree.exit();
}

/// `)`; anything else before it is one error node.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), if g::on(text(*old(p)), old(p).tree@.pos, K::RParen) && g::clear(
            text(*old(p)),
            old(p).tree@.pos,
        ) {
            Some(old(p).tree@.pos + 1)
        } else {
            None
        }),
)]
fn close(p: &mut P<'_>) {
    p.gate_stray();
    if p.eat(K::RParen) {
        return;
    }
    if p.tree.at_eof() {
        let here = p.cursor();
        p.refuse(here, says::CLOSE);
    } else {
        let end = p.end;
        p.stray(end);
        p.tree.err_until(UNEXPECTED, CLOSE);
        if p.eat(K::RParen) {
            return;
        }
    }
    p.error("missing `)`");
}

/// A field or a transformer, an operator, and its value: libsinsp's
/// `parse_field_remainder` or `parse_field_or_transformer_remainder`, then
/// `parse_condition`.
#[verus_spec(
    requires
        held(*old(p)),
        old(p).tree@.live(),
        g::on(text(*old(p)), old(p).tree@.pos, K::FieldName) || g::on(
            text(*old(p)),
            old(p).tree@.pos,
            K::TransformerName,
        ),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), match g::tested(text(*old(p)), old(p).tree@.pos) {
            Some(e) => g::condition(text(*old(p)), e),
            None => None,
        }),
)]
fn comparison(p: &mut P<'_>) {
    let m = p.start();
    if at(p, K::FieldName) {
        // `parse_field_remainder`, once the name is read.
        p.frame(At::TokenEnd);
        field(p);
        p.leave();
    } else if is_val(p) {
        let here = p.cursor();
        p.refuse(here, says::CHECK);
        p.err_and_bump(VAL_ONLY_RIGHT);
    } else if at(p, K::TransformerName) {
        call(p, Call::Check);
    }
    p.frame(At::End);
    condition(p);
    p.leave();
    p.complete(m, K::Comparison);
}

/// `parse_condition`: the operator and its right side.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), g::condition(text(*old(p)), old(p).tree@.pos)),
)]
fn condition(p: &mut P<'_>) {
    match operator(p) {
        Operator::Unary => {}
        Operator::Compare(end) => value(p, end),
        Operator::Number => {
            p.frame(At::End);
            number_value(p);
            p.leave();
        }
        Operator::List => {
            p.frame(At::End);
            list_value(p, true);
            p.leave();
        }
        Operator::Missing => {
            let here = p.cursor();
            p.refuse(here, says::OPERATOR);
            p.error("expected an operator");
        }
    }
}

#[verus_verify]
const VAL_ONLY_RIGHT: &str = "`val(` takes a field on the right of an operator only";

/// `val(`, which libsinsp reads on the right of an operator only.
#[verus_spec(r =>
    requires
        held(*p),
    ensures
        r ==> p.tree@.live() && g::on(text(*p), p.tree@.pos, K::TransformerName),
        cut(*p) || r == g::val(text(*p), p.tree@.pos),
)]
fn is_val(p: &P<'_>) -> bool {
    at(p, K::TransformerName) && p.tree.nth_text(0) == "val("
}

/// `name`, with its `[argument]` when the `[` follows at once.
#[verus_spec(
    requires
        held(*old(p)),
        old(p).tree@.live(),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), g::field(text(*old(p)), old(p).tree@.pos)),
)]
fn field(p: &mut P<'_>) {
    proof! {
        reveal(g::field);
    }
    let m = p.start();
    let end = end_of_current(p);
    p.bump();
    if adjacent(p, end, K::LBracket) {
        field_argument(p);
    }
    p.complete(m, K::Field);
}

/// `[` and an argument, a quoted string or a bare string, and `]`, with no
/// blank between them: libsinsp's `parse_optional_field_arg` lexes each
/// where the last ended.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p).tree@.live(),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), g::subscript(text(*old(p)), old(p).tree@.pos)),
)]
fn field_argument(p: &mut P<'_>) {
    proof! {
        reveal(g::subscript);
    }
    let m = p.start();
    let mut end = end_of_current(p);
    p.bump();
    // libsinsp's bare argument holds backspaces, which are no POSIX space.
    let leading = past_backspaces(p.bytes, end);
    if touches(p, end) && at(p, K::QuotedString) {
        end = end_of_current(p);
        quoted(p);
    } else {
        let value = p.start();
        let glued = if touches(p, end) || touches(p, leading) {
            glue(p, true)
        } else {
            None
        };
        if let Some(after) = glued {
            end = after;
            p.complete(value, K::ArgumentValue);
        } else if leading > end {
            // Backspaces alone.
            end = leading;
            p.end = leading;
            p.complete(value, K::ArgumentValue);
        } else {
            p.abandon(value);
            let here = p.end;
            p.refuse(here, says::FIELD_ARGUMENT);
            p.error("expected a field argument");
        }
    }
    if !(touches(p, end) && p.eat(K::RBracket)) {
        let here = p.end;
        p.refuse(here, says::CLOSE_ARGUMENT);
        p.error("missing `]`");
    }
    p.complete(m, K::FieldArgument);
}

/// Whether the current token ends a bare string: a value, or a field's
/// argument in a `subscript`. The text's end does.
#[verus_spec(r =>
    requires
        held(*p),
    ensures
        !r ==> p.tree@.live(),
        cut(*p) || r == (p.tree@.pos == p.tree@.toks.len() || g::ends_run(
            text(*p),
            p.tree@.pos,
            subscript,
        )),
)]
fn ends_run(p: &P<'_>, subscript: bool) -> bool {
    proof! {
        reveal(g::ends_run);
    }
    let kind = p.tree.nth(0);
    kind.0 == K::Eof.raw().0
        || if subscript {
            ARGUMENT_STOP.contains(kind)
        } else {
            VALUE_STOP.contains(kind)
        }
}

/// A run of tokens that touch, none of them one that ends it: what libsinsp
/// reads as one bare string, and its last token. Where the string ends.
#[verus_spec(r =>
    requires
        held(*old(p)),
    ensures
        held(*final(p)),
        follows(*final(p), *old(p)),
        lost(*old(p)) || cut(*final(p)) || {
            let x = text(*old(p));
            let i = old(p).tree@.pos;
            &&& !failed(*final(p))
            &&& level(*final(p), *old(p))
            &&& (r is Some) == (i < x.t.len() && !g::ends_run(x, i, subscript))
            &&& r matches Some(end) ==> {
                &&& settled(*final(p))
                &&& i < final(p).tree@.pos == g::run(x, i + 1, subscript)
                &&& end == final(p).end == g::past_backspaces(
                    x.b,
                    g::end(x, final(p).tree@.pos - 1),
                )
            }
            &&& r is None ==> final(p).tree@.pos == i && final(p).end == old(p).end
        },
)]
fn glue(p: &mut P<'_>, subscript: bool) -> Option<usize> {
    proof_decl! {
        let ghost begun = *p;
        let ghost x = text(*p);
        let ghost i = p.tree@.pos;
    }
    if ends_run(p, subscript) {
        return None;
    }
    let (start, mut end) = extent_of_current(p);
    p.tree.bump();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            held(*p),
            x == text(begun),
            i == begun.tree@.pos,
            follows(*p, begun),
            lost(begun) || cut(*p) || {
                &&& !failed(*p)
                &&& level(*p, begun)
                &&& i < p.tree@.pos
                &&& g::run(x, i + 1, subscript) == g::run(x, p.tree@.pos, subscript)
                &&& end == g::end(x, p.tree@.pos - 1)
            },
        ensures
            lost(begun) || cut(*p) || p.tree@.pos == x.t.len() || g::ends_run(
                x,
                p.tree@.pos,
                subscript,
            ) || !g::glued(x.b, end as int, g::start(x, p.tree@.pos)),
        decreases p.tree@.left(),
    ))]
    while !ends_run(p, subscript) {
        proof! {
            reveal_with_fuel(g::run, 2);
        }
        let (from, to) = extent_of_current(p);
        if !glued(p.bytes, end, from) {
            break;
        }
        end = to;
        p.tree.bump();
    }
    proof! {
        reveal_with_fuel(g::run, 2);
    }
    let extent = past_backspaces(p.bytes, end);
    p.last = Last::Plain(range(start, extent));
    p.end = extent;
    Some(extent)
}

#[verus_verify]
enum Operator {
    Unary,
    /// A string operator, which ends at the offset.
    Compare(usize),
    /// `<`, `<=`, `>` or `>=`.
    Number,
    List,
    Missing,
}

/// The string operators that are words (a modifier may follow them).
#[verus_spec(r => ensures r == g::text_operator(word@))]
fn text_operator(word: &str) -> bool {
    proof! {
        reveal(g::text_operator);
    }
    word == "contains"
        || word == "icontains"
        || word == "bcontains"
        || word == "startswith"
        || word == "bstartswith"
        || word == "endswith"
        || word == "glob"
        || word == "iglob"
        || word == "regex"
}

/// The list operators.
#[verus_spec(r => ensures r == g::list_operator(word@))]
fn list_operator(word: &str) -> bool {
    proof! {
        reveal(g::list_operator);
    }
    word == "in" || word == "intersects" || word == "pmatch"
}

/// The operator after a field: `exists`, `=`, `==`, `!=`, `<`, `<=`, `>`,
/// `>=`, a string operator, or a list operator.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        follows(*final(p), *old(p)),
        lost(*old(p)) || cut(*final(p)) || {
            let x = text(*old(p));
            let i = old(p).tree@.pos;
            let j = final(p).tree@.pos;
            let whole = g::condition(x, i);
            if failed(*final(p)) {
                whole is None
            } else {
                &&& level(*final(p), *old(p))
                &&& i < j || r is Missing
                &&& match r {
                    Operator::Unary => whole == Some(j),
                    Operator::Compare(end) => whole == g::text_value(x, j) && end == g::end(
                        x,
                        j - 1,
                    ),
                    Operator::Number => whole == g::number(x, j),
                    Operator::List => whole == g::list(x, j, true),
                    Operator::Missing => whole is None,
                }
            }
        },
)]
fn operator(p: &mut P<'_>) -> Operator {
    proof! {
        reveal(g::condition);
        reveal(g::text_operator);
        reveal(g::list_operator);
        reveal(g::blank_after);
    }
    p.gate(says::OPERATOR);
    if at(p, K::Identifier) {
        let text = p.tree.nth_text(0);
        // libsinsp's `lex_operator_list` reads a word operator only with a
        // blank after it.
        let (node, op) = if text == "exists" {
            (K::UnaryOperator, Operator::Unary)
        } else if text_operator(text) {
            if !matches!(byte_after(p), Some(b) if libsinsp_blank(b)) {
                return Operator::Missing;
            }
            (K::ComparisonOperator, Operator::Compare(end_of_current(p)))
        } else if list_operator(text) {
            (K::ListOperator, Operator::List)
        } else {
            return Operator::Missing;
        };
        let m = p.start();
        p.bump();
        p.complete(m, node);
        return op;
    }
    // A symbol, with an `=` that touches it: `==`, `!=`, `<=`, `>=`.
    let other = at(p, K::Other);
    let text = p.tree.nth_text(0);
    let bang = other && text == "!";
    let number = other && (text == "<" || text == ">");
    if !(bang || number || at(p, K::Eq)) {
        return Operator::Missing;
    }
    let touching = touched_by(p, K::Eq);
    if bang && !touching {
        // A lone `!` is no operator.
        let m = p.start();
        let here = p.cursor();
        p.refuse(here, says::OPERATOR);
        p.tree.bump();
        p.complete(m, K::Error);
        p.error("expected `!=`");
        return Operator::Missing;
    }
    let m = p.start();
    let mut end = end_of_current(p);
    p.bump();
    if touching {
        end = end_of_current(p);
        p.bump();
    }
    p.complete(m, K::ComparisonOperator);
    if number {
        Operator::Number
    } else {
        Operator::Compare(end)
    }
}

/// A number operator's right side: one number or a transformer, which is all
/// libsinsp's `parse_num_value_or_transformer` lexes. What touches a number
/// is a stray token.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), g::number(text(*old(p)), old(p).tree@.pos)),
)]
fn number_value(p: &mut P<'_>) {
    proof! {
        reveal(g::number);
    }
    if p.blocked().is_some() {
        p.probe();
        p.gate(says::NUMBER);
    }
    if at(p, K::TransformerName) {
        call(p, Call::Value);
        return;
    }
    p.probe();
    p.gate(says::NUMBER);
    if at(p, K::Number) {
        let m = p.start();
        p.bump();
        p.complete(m, K::BareString);
    } else {
        let here = p.cursor();
        p.refuse(here, says::NUMBER);
        p.error("expected a number value or a field with a valid transformer");
    }
}

/// A string operator's right side, the operator ending at `op_end`: a value,
/// or a modifier and a list.
#[verus_spec(
    requires
        ready(*old(p)),
        lost(*old(p)) || op_end == g::end(text(*old(p)), old(p).tree@.pos - 1),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), g::text_value(text(*old(p)), old(p).tree@.pos)),
)]
fn value(p: &mut P<'_>, op_end: usize) {
    proof! {
        reveal(g::text_value);
        reveal(g::string);
    }
    if modifier_follows(p, op_end) {
        let m = p.start();
        p.bump();
        p.complete(m, K::OperatorModifier);
        // `parse_list_value`, past the modifier and its blank.
        p.frame(At::Cursor);
        list_value(p, false);
        p.leave();
        return;
    }
    // `parse_str_value_or_transformer`.
    p.frame(At::Cursor);
    if p.blocked().is_some() {
        p.probe();
        p.gate(says::STRING);
    }
    if at(p, K::TransformerName) {
        call(p, Call::Value);
    } else {
        p.probe();
        p.gate(says::STRING);
        if !quoted(p) {
            bare_value(p);
        }
    }
    p.leave();
}

/// A string operator's bare string.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), g::bare(text(*old(p)), old(p).tree@.pos)),
)]
fn bare_value(p: &mut P<'_>) {
    proof! {
        reveal(g::bare);
    }
    let m = p.start();
    if glue(p, false).is_some() {
        p.complete(m, K::BareString);
        if let Some(paren) = glued_transformer(p) {
            p.stray(paren);
        }
    } else {
        p.abandon(m);
        let here = p.cursor();
        p.refuse(here, says::STRING);
        p.error("expected a value");
    }
}

/// A transformer's name that touches the bare string just read (`<len(`
/// after a string operator): libsinsp's string goes on to its `(`, where it
/// stops. That `(`, with libsinsp's last token made the whole string.
#[verus_spec(r =>
    requires
        held(*old(p)),
    ensures
        held(*final(p)),
        quiet(*final(p), *old(p)),
        cut(*old(p)) || (r is Some) == (g::on(
            text(*old(p)),
            old(p).tree@.pos,
            K::TransformerName,
        ) && g::start(text(*old(p)), old(p).tree@.pos) == old(p).end),
)]
fn glued_transformer(p: &mut P<'_>) -> Option<usize> {
    if !adjacent(p, p.end, K::TransformerName) {
        return None;
    }
    let paren = end_of_current(p).saturating_sub(1);
    if let Last::Plain(glued) = p.last {
        p.last = Last::Plain(range(bounds(glued).0, paren));
    }
    p.or_paren = false;
    Some(paren)
}

/// libsinsp's `lex_str_op_modifier`, `list_value_follows` and
/// `bool_keyword_follows`: the current token is a modifier when a blank
/// comes before and after it and a list or a list's name follows that is not
/// a boolean keyword. Anything else is a value, and a word after it ends the
/// condition (libsinsp: `unexpected token`).
#[verus_spec(r =>
    requires
        held(*p),
        lost(*p) || op_end == g::end(text(*p), p.tree@.pos - 1),
    ensures
        r ==> p.tree@.live(),
        lost(*p) || r == g::modifies(text(*p), p.tree@.pos),
)]
fn modifier_follows(p: &P<'_>, op_end: usize) -> bool {
    proof! {
        reveal(g::modifies);
    }
    if !(word(p, "oneof") || word(p, "anyof") || word(p, "allof")) {
        return false;
    }
    let (Some(this), Some(next)) = (p.tree.current_range(), p.tree.nth_range(1)) else {
        return false;
    };
    let ((start, end), (next, _)) = (bounds(this), bounds(next));
    blanks(p.bytes, op_end, start)
        && blanks(p.bytes, end, next)
        && (p.tree.nth(1).0 == K::LParen.raw().0 || names_list(p.tree.nth_text(1)))
}

/// Whether `text` starts as a list's name does, and not with `and`, `or` or
/// `not` and what is no letter or digit (`bool_keyword_follows`: `not_a`
/// counts). Trusted: Verus has no contract for the tests of a `str`.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == g::names_list(text@))]
fn names_list(text: &str) -> bool {
    text.starts_with(|c: char| c.is_ascii_alphabetic())
        && !["and", "or", "not"].iter().any(|kw| {
            text.strip_prefix(kw)
                .is_some_and(|rest| !rest.starts_with(|c: char| c.is_ascii_alphanumeric()))
        })
}

/// A list: `(a, b)`, or a list's name; after a list operator also a transformer.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), g::list(text(*old(p)), old(p).tree@.pos, transformers)),
)]
fn list_value(p: &mut P<'_>, transformers: bool) {
    proof! {
        reveal(g::list);
    }
    let expected = if transformers {
        says::LIST
    } else {
        says::LIST_OR_IDENTIFIER
    };
    if p.blocked().is_some() {
        if transformers {
            p.probe();
        }
        p.gate(expected);
    }
    if at(p, K::LParen) {
        value_list(p);
    } else if transformers && at(p, K::TransformerName) {
        call(p, Call::Value);
    } else if at(p, K::Identifier) {
        if transformers {
            p.probe();
        }
        let m = p.start();
        p.bump();
        p.complete(m, K::ListReference);
    } else {
        if transformers {
            p.probe();
        }
        let here = p.cursor();
        // libsinsp's `lex_identifier` reads the name before a `.` or a
        // `(`: what follows it is a stray token.
        let name = if touches(p, here) {
            name_length(p.tree.current_text())
        } else {
            0
        };
        if name > 0 {
            let end = here.saturating_add(name);
            p.last = Last::Plain(range(here, end));
            p.or_paren = false;
            p.stray(end);
        } else {
            p.refuse(here, expected);
        }
        p.error("expected a list");
    }
}

/// How long the name `text` starts with is. Claims nothing: it places a message.
#[verus_verify(external_body)]
fn name_length(text: &str) -> usize {
    if !text.starts_with(|c: char| c.is_ascii_alphabetic()) {
        return 0;
    }
    text.bytes()
        .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
        .count()
}

/// `try_parse_list_expr`, at its `(`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p).tree@.live(),
        cut(*old(p)) || g::on(text(*old(p)), old(p).tree@.pos, K::LParen),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), g::value_list(text(*old(p)), old(p).tree@.pos)),
)]
fn value_list(p: &mut P<'_>) {
    proof! {
        reveal(g::value_list);
        reveal(g::string);
    }
    let m = p.start();
    p.bump();
    if p.depth.saturating_add(p.leaked).saturating_add(1) >= LIBSINSP_MAX_DEPTH {
        // The first item's frame: where libsinsp's depth fails, it catches
        // that too, and wants the `)` there. It goes on counting the frame.
        if at(p, K::RParen) {
            p.leaked = p.leaked.saturating_add(1);
        } else {
            let here = p.cursor();
            p.refuse_depth(here, says::CLOSE);
        }
    }
    p.gate(says::CLOSE);
    if refused_first_item_closes(p) {
        // libsinsp's `try_parse_list_expr` catches the failure of the first
        // item, and `lex_quoted_str` has moved past the string before
        // `unescape_str` threw: the `)` that touches it closes an empty list.
        p.bump();
    } else if !at(p, K::RParen) {
        values(p);
    }
    if !p.eat(K::RParen) {
        let here = p.cursor();
        p.refuse(here, says::CLOSE);
        p.error("missing `)`");
    }
    p.complete(m, K::ValueList);
}

/// Whether the current token, a list's first item, is a quoted string whose
/// escapes libsinsp refuses, and a `)` touches it: no blank, as libsinsp lexes
/// none between its catch and the `)`.
#[verus_spec(r =>
    requires
        held(*p),
    ensures
        r ==> p.tree@.live(),
        cut(*p) || r == (g::on(text(*p), p.tree@.pos, K::QuotedString) && !g::escapes(
            text(*p),
            p.tree@.pos,
        ) && g::touched(text(*p), p.tree@.pos, K::RParen)),
)]
fn refused_first_item_closes(p: &P<'_>) -> bool {
    proof! {
        reveal(g::escapes);
    }
    at(p, K::QuotedString)
        && touched_by(p, K::RParen)
        && refused_escape(p.tree.current_text()).is_some()
}

/// The items of a list, one or more.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), g::values(text(*old(p)), old(p).tree@.pos)),
)]
fn values(p: &mut P<'_>) {
    proof_decl! {
        let ghost begun = *p;
        let ghost x = text(*p);
        let ghost whole = g::values(x, p.tree@.pos);
    }
    let mut first = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            x == text(begun),
            begun == *old(p),
            whole == g::values(x, begun.tree@.pos),
        invariant_except_break
            items_so_far(*p, begun, whole, g::values(x, p.tree@.pos)),
        ensures
            ready(*p),
            reads(*p, begun, whole),
        decreases p.tree@.left(),
    ))]
    loop {
        list_item(p, first);
        first = false;
        p.gate(says::CLOSE);
        if !p.eat(K::Comma) {
            break;
        }
    }
}

/// A list's item (`parse_str_value_or_transformer(true)`). libsinsp catches
/// the failure of the first one, and wants the `)` where it stopped.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), if g::clear(text(*old(p)), old(p).tree@.pos) {
            g::string(text(*old(p)), old(p).tree@.pos)
        } else {
            None
        }),
)]
fn list_item(p: &mut P<'_>, first: bool) {
    let here = p.cursor();
    if first {
        p.gate(says::CLOSE);
        list_item_rest(p, first, here);
    } else {
        p.frame(At::End);
        p.gate(says::STRING_ITEM);
        list_item_rest(p, first, here);
        p.leave();
    }
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), g::string(text(*old(p)), old(p).tree@.pos)),
)]
fn list_item_rest(p: &mut P<'_>, first: bool, here: usize) {
    proof! {
        reveal(g::string);
        reveal(g::bare);
        reveal(g::escapes);
    }
    if first && at(p, K::QuotedString) && refused_escape(p.tree.current_text()).is_some() {
        let end = end_of_current(p);
        p.refuse(end, says::CLOSE);
    }
    if quoted(p) {
        return;
    }
    let m = p.start();
    if glue(p, false).is_some() {
        p.complete(m, K::BareString);
        if let Some(paren) = glued_transformer(p) {
            p.refuse(paren, says::CLOSE);
        }
    } else {
        p.abandon(m);
        if at(p, K::TransformerName) {
            // libsinsp's bare string is the name, and its `(` is stray.
            let paren = end_of_current(p).saturating_sub(1);
            p.refuse(paren, says::CLOSE);
        }
        p.refuse(
            here,
            if first {
                says::CLOSE
            } else {
                says::STRING_ITEM
            },
        );
        p.err_recover("expected a value", ITEM_END);
    }
}

/// Where a transformer stands: libsinsp reads it with different frames
/// around it there.
#[verus_verify]
#[derive(Clone, Copy)]
enum Call {
    /// The left of an operator (`parse_check`).
    Check,
    /// The right of one (`try_parse_transformer_or_val`).
    Value,
    /// A transformer's argument (`parse_field_transformer_arg`).
    Argument,
    /// A transformer list's item (`parse_transformer_list_arg`).
    ListItem,
}

/// A transformer: `name(` arguments `)`, with an optional `[argument]`.
/// `val(` takes one field and makes a value transformer.
#[verus_spec(
    requires
        held(*old(p)),
        old(p).tree@.live(),
        cut(*old(p)) || g::on(text(*old(p)), old(p).tree@.pos, K::TransformerName),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), g::call(text(*old(p)), old(p).tree@.pos)),
    decreases old(p).tree@.left(), 0nat,
)]
fn call(p: &mut P<'_>, place: Call) {
    let val = is_val(p);
    if !p.tree.enter() {
        return;
    }
    if matches!(place, Call::Value) {
        // `try_parse_transformer_or_val`.
        p.frame(At::Cursor);
    }
    let m = p.start();
    p.bump();
    if val {
        val_field(p);
    } else {
        // `parse_field_or_transformer_remainder`, its blank read before it
        // but for an argument.
        p.frame(if matches!(place, Call::Argument) {
            At::End
        } else {
            At::Cursor
        });
        arguments(p);
        p.leave();
    }
    let end = end_of_current(p);
    if p.eat(K::RParen) {
        if adjacent(p, end, K::LBracket) {
            field_argument(p);
        }
    } else {
        let here = p.cursor();
        p.refuse(here, says::CLOSE_TRANSFORMER);
        p.error("missing `)`");
    }
    if matches!(place, Call::Value) {
        p.leave();
    }
    p.complete(
        m,
        if val {
            K::ValueTransformer
        } else {
            K::FieldTransformer
        },
    );
    p.tree.exit();
}

/// The field in a `val(`, to the token after it.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), g::val_argument(text(*old(p)), old(p).tree@.pos)),
)]
fn val_field(p: &mut P<'_>) {
    let here = p.cursor();
    p.gate(says::VAL_FIELD);
    if at(p, K::FieldName) {
        p.frame(At::TokenEnd);
        field(p);
        p.leave();
        p.gate(says::CLOSE_TRANSFORMER);
    } else {
        p.refuse(here, says::VAL_FIELD);
        p.error("expected a field");
    }
}

/// The arguments of a transformer, one or more.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), g::arguments(text(*old(p)), old(p).tree@.pos)),
    decreases old(p).tree@.left(), 3nat,
)]
fn arguments(p: &mut P<'_>) {
    proof_decl! {
        let ghost begun = *p;
        let ghost x = text(*p);
        let ghost whole = g::arguments(x, p.tree@.pos);
    }
    let mut first = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            x == text(begun),
            begun == *old(p),
            whole == g::arguments(x, begun.tree@.pos),
        invariant_except_break
            items_so_far(*p, begun, whole, g::arguments(x, p.tree@.pos)),
        ensures
            ready(*p),
            reads(*p, begun, whole),
        decreases p.tree@.left(),
    ))]
    loop {
        // `parse_field_transformer_arg`.
        p.frame(if first { At::Cursor } else { At::End });
        first = false;
        p.gate(says::TRANSFORMER_ARGUMENT);
        transformer_argument(p);
        p.leave();
        p.gate(says::CLOSE_TRANSFORMER);
        if !p.eat(K::Comma) {
            break;
        }
    }
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), g::argument(text(*old(p)), old(p).tree@.pos)),
    decreases old(p).tree@.left(), 2nat,
)]
fn transformer_argument(p: &mut P<'_>) {
    if at(p, K::LParen) {
        transformer_list(p);
    } else if !item(p, Call::Argument, says::TRANSFORMER_ARGUMENT) {
        p.err_recover("expected a transformer argument", ITEM_END);
    }
}

/// A field, a number, a quoted string or a transformer, or `message` refused.
/// Whether it read the token there, right or wrong.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), g::item(text(*old(p)), old(p).tree@.pos)),
        !r ==> lost(*final(p)),
    decreases old(p).tree@.left(), 1nat,
)]
fn item(p: &mut P<'_>, place: Call, message: &'static str) -> bool {
    if at(p, K::FieldName) {
        p.frame(At::TokenEnd);
        field(p);
        p.leave();
    } else if at(p, K::Number) {
        p.bump();
    } else if at(p, K::QuotedString) {
        quoted(p);
    } else if is_val(p) {
        let here = p.cursor();
        p.refuse(here, message);
        p.err_and_bump(VAL_ONLY_RIGHT);
    } else if at(p, K::TransformerName) {
        call(p, place);
    } else {
        let here = p.cursor();
        p.refuse(here, message);
        return false;
    }
    true
}

/// `parse_transformer_list`, at its `(`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p).tree@.live(),
        cut(*old(p)) || g::on(text(*old(p)), old(p).tree@.pos, K::LParen),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), g::argument_list(text(*old(p)), old(p).tree@.pos)),
    decreases old(p).tree@.left(), 0nat,
)]
fn transformer_list(p: &mut P<'_>) {
    let m = p.start();
    p.bump();
    p.gate(says::LIST_ARGUMENT);
    if !at(p, K::RParen) {
        list_arguments(p);
    }
    if !p.eat(K::RParen) {
        let here = p.cursor();
        p.refuse(here, says::CLOSE_LIST);
        p.error("missing `)`");
    }
    p.complete(m, K::TransformerList);
}

/// The items of a transformer list, one or more.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(*final(p), *old(p), g::items(text(*old(p)), old(p).tree@.pos)),
    decreases old(p).tree@.left(), 2nat,
)]
fn list_arguments(p: &mut P<'_>) {
    proof_decl! {
        let ghost begun = *p;
        let ghost x = text(*p);
        let ghost whole = g::items(x, p.tree@.pos);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            x == text(begun),
            begun == *old(p),
            whole == g::items(x, begun.tree@.pos),
        invariant_except_break
            items_so_far(*p, begun, whole, g::items(x, p.tree@.pos)),
        ensures
            ready(*p),
            reads(*p, begun, whole),
        decreases p.tree@.left(),
    ))]
    loop {
        p.gate(says::LIST_ARGUMENT);
        if !item(p, Call::ListItem, says::LIST_ARGUMENT) {
            p.err_recover("expected a list item", ITEM_END);
        }
        p.gate(says::CLOSE_LIST);
        if !p.eat(K::Comma) {
            break;
        }
    }
}

// ---------------------------------------------------------------------------
// What the editor reads from the tree.

/// Whether `text` is all of `[+-]?[0-9]+([.][0-9]*)?([eE][+-][0-9]+)?` or
/// `0[xX][0-9a-fA-F]+`: the grammar's `number`.
pub(crate) fn is_number(text: &[u8]) -> bool {
    if let [b'0', b'x' | b'X', hex @ ..] = text
        && !hex.is_empty()
        && hex.iter().all(u8::is_ascii_hexdigit)
    {
        return true;
    }
    let digits = |s: &[u8]| s.iter().take_while(|b| b.is_ascii_digit()).count();
    let mut rest = text
        .strip_prefix(b"+")
        .or_else(|| text.strip_prefix(b"-"))
        .unwrap_or(text);
    let n = digits(rest);
    if n == 0 {
        return false;
    }
    rest = &rest[n..];
    if let Some(fraction) = rest.strip_prefix(b".") {
        rest = &fraction[digits(fraction)..];
    }
    if let [b'e' | b'E', b'+' | b'-', exponent @ ..] = rest {
        let n = digits(exponent);
        if n == 0 {
            return false;
        }
        rest = &exponent[n..];
    }
    rest.is_empty()
}

/// Whether the parser found a syntax error in `source`. Not the verdict of
/// the analysis (that is libsinsp's parser): whether the tree is clean.
#[must_use]
pub fn tree_has_error(source: &str) -> bool {
    !parse_memo(source).1.errors.is_empty()
}

/// Every field a condition mentions, in source order, once.
#[must_use]
pub fn tree_fields(source: &str) -> Vec<String> {
    field_names_of(&parse_memo(source).0)
}

fn field_names_of(root: &SyntaxNode) -> Vec<String> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for token in root
        .descendants_with_tokens()
        .filter_map(NodeOrToken::into_token)
        .filter(|t| t.kind() == K::FieldName && t.parent().is_some_and(|p| p.kind() == K::Field))
    {
        let name = token.text().to_string();
        if seen.insert(name.clone()) {
            out.push(name);
        }
    }
    out
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

broadcast use {
    group_follows,
    states::lemma_follows,
    states::lemma_reached,
    states::lemma_nothing_stops,
};

/// The lexemes of `source`: what `lex` returns.
pub uninterp spec fn lexemes_of(source: Seq<char>) -> Seq<Lexeme>;

/// The text of `source` as the grammar reads it.
spec fn text_of(source: &str) -> g::Text {
    g::Text { t: tokens_in(source@, lexemes_of(source@), g::unread()), b: source.spec_bytes() }
}

/// What a parse says of a text the grammar takes, or does not.
spec fn verdict(r: (Parse, Option<Refusal>), taken: bool) -> bool {
    if r.0.errors@.len() == 0 && r.1 is None {
        // Neither an error nor a refusal: the grammar accepts, whatever the limits did.
        taken
    } else {
        // Either: the grammar refuses, or one of them says which limit was hit.
        !taken || limited(kinds_of(r.0.errors@)) || (r.1 matches Some(refusal) && refusal.deep)
    }
}

/// No condition is empty.
proof fn lemma_nothing(x: g::Text)
    ensures
        x.t.len() == 0 ==> g::or_expr(x, 0) is None,
{
    if x.t.len() == 0 {
        assert(g::check(x, 0) is None);
        assert(g::negated(x, 0) is None) by {
            reveal(g::negates);
        }
        assert(g::not_expr(x, 0) is None);
        assert(g::and_expr(x, 0) is None);
    }
}

/// A string with no backslash has no escape libsinsp refuses.
proof fn lemma_unescaped_plain(b: Seq<u8>, delim: u8)
    requires
        forall|k: int| 0 <= k < b.len() ==> #[trigger] b[k] != 0x5c,
    ensures
        crate::expr::unescaped(b, delim) is Some,
    decreases b.len(),
{
    if b.len() > 0 {
        let rest = b.drop_first();
        assert forall|k: int| 0 <= k < rest.len() implies #[trigger] rest[k] != 0x5c by {
            assert(rest[k] == b[k + 1]);
        }
        lemma_unescaped_plain(rest, delim);
    }
}

} // verus!

/// What the parser is before, in and after a rule, for the contracts above. Ghost only.
#[cfg(verus_keep_ghost)]
mod states;

#[cfg(test)]
mod tests {
    use super::{
        GRAMMAR, K, NodeOrToken, SyntaxNode, TextRange, TextSize, bounds, is_number, lexemes,
        name_length, names_list, range, spells,
    };
    use crate::assist::token_at;
    use crate::debug_refusal;

    /// What the proof of the parser trusts of the functions it cannot see
    /// into (`docs/internal/proofs.md`).
    #[test]
    fn a_trusted_function_does_what_its_contract_says() {
        let (start, end) = (TextSize::from(3), TextSize::from(8));
        assert_eq!(bounds(TextRange::new(start, end)), (3, 8));
        assert_eq!(bounds(range(3, 8)), (3, 8));
        // A message's range never runs backwards.
        assert_eq!(bounds(range(8, 3)), (8, 8));

        assert!(spells(b"a or b", 2, "or"));
        assert!(spells(b"a or", 2, "or"));
        for (at, word) in [(1, "or"), (3, "or"), (2, "or  "), (6, "or"), (7, "")] {
            assert!(!spells(b"a or b", at, word), "{at} {word}");
        }
        assert_eq!(name_length("a_1.b"), 3);
        assert_eq!(name_length("1a"), 0);
        assert_eq!(name_length(""), 0);

        let source = "a and (b or not c)";
        let spans = |of: &str| -> Vec<_> {
            lexemes(of)
                .into_iter()
                .map(|l| (l.kind.0, l.range))
                .collect()
        };
        assert_eq!(spans(source), spans(source));
        assert_eq!(GRAMMAR.eof, K::Eof.raw());
    }

    /// `names_list` against its specification (`grammar::names_list`), over
    /// every text of up to four characters that could tell them apart.
    #[test]
    fn a_lists_name_starts_with_a_letter_and_is_no_keyword() {
        let letter = |c: Option<char>| c.is_some_and(|c| c.is_ascii_alphabetic());
        let keyword = |t: &[char], kw: &str| {
            let n = kw.len();
            t.len() >= n
                && t.iter().take(n).copied().eq(kw.chars())
                && !(letter(t.get(n).copied()) || t.get(n).is_some_and(char::is_ascii_digit))
        };
        let mut texts: Vec<Vec<char>> = vec![Vec::new()];
        let mut from = 0;
        for _ in 0..4 {
            let until = texts.len();
            for i in from..until {
                for c in "andortAZz_09.é".chars() {
                    let mut text = texts.get(i).cloned().unwrap_or_default();
                    text.push(c);
                    texts.push(text);
                }
            }
            from = until;
        }
        for t in &texts {
            let expected =
                letter(t.first().copied()) && !["and", "or", "not"].iter().any(|kw| keyword(t, kw));
            let text: String = t.iter().collect();
            assert_eq!(names_list(&text), expected, "{text:?}");
        }
        assert_eq!(texts.len(), 41_371);
    }

    /// What libsinsp's own parser answers (`parser.cpp` compiled at the pinned
    /// revision), its message and cursor (#5267).
    #[test]
    fn an_empty_list_at_the_limit_leaves_a_frame_open() {
        let nested = |inner: &str, depth: usize, rest: &str| {
            let text = format!(
                "{}{inner}{}{rest}",
                "a and(".repeat(depth),
                ")".repeat(depth)
            );
            debug_refusal(&text)
        };
        let refused = |message: &str, at: usize| Some((message.to_owned(), at));
        let unbalanced = "parser fatal error: recursion is unbalanced";
        assert_eq!(nested("a.b in ()", 30, ""), None);
        assert_eq!(nested("a.b in ()", 31, ""), refused(unbalanced, 226));
        assert_eq!(nested("a.b in ( )", 31, " and b"), refused(unbalanced, 233));
        assert_eq!(nested("a.b in ()", 31, " x"), refused(unbalanced, 227));
        // The descent that follows fails first, one frame early or on a word.
        assert_eq!(
            nested("a.b in ()", 31, " orx"),
            refused("expected blank or '(' after 'or'", 229)
        );
        // A vertical tab is looked at in the frame that fails.
        assert_eq!(
            debug_refusal(&format!("{}\u{b}", "not(".repeat(24))),
            refused("exceeded max depth limit of 100", 96)
        );
    }

    /// libsinsp reads a string to the first NUL: it is unclosed there (#5266).
    #[test]
    fn a_nul_leaves_a_string_unclosed() {
        for text in [
            "len(\"\0\") = 1",
            "a.b[\"a\0\"] exists",
            "join('\0', (a.b, a.b)) = x",
            "a.b = \"a\0\"",
            "a.b in ('a\0')",
        ] {
            assert!(debug_refusal(text).is_some(), "{text:?}");
            assert_eq!(debug_refusal(&text.replace('\0', "b")), None, "{text:?}");
        }
    }

    /// libsinsp's `lex_blank` skips a backspace.
    #[test]
    fn a_backspace_is_a_blank_before_and_after_a_tunings_keyword() {
        for text in [
            "\u{8}or m",
            " \u{8} and (m)",
            "or m",
            "\u{8}m",
            "and\u{8}m",
            "or\u{8}(m)",
            " and\u{8}not m",
        ] {
            assert_eq!(debug_refusal(text), None, "{text:?}");
        }
        for text in ["\u{b}or m", "\u{8}or (", "\u{8})"] {
            assert!(debug_refusal(text).is_some(), "{text:?}");
        }
    }

    /// A vertical tab and a no-break space are blanks to the tuning's check and
    /// none to the lexer: the refusal still names the tuned rule's condition.
    #[test]
    fn a_tuning_behind_a_space_the_lexer_does_not_read_is_named() {
        for text in ["\u{b}or m", "\u{a0}and m"] {
            assert_eq!(
                debug_refusal(text),
                Some((
                    "unexpected token after 'tuned_rule_condition', expecting 'or', 'and'"
                        .to_owned(),
                    0
                )),
                "{text:?}"
            );
        }
    }

    /// Found by review (#1404): the hovered token was found with rowan's
    /// `token_at_offset`, which recurses once per tree level. On a tree
    /// 50,000 levels deep (built by hand: the parser stops near 2,050) that
    /// overflows a 1 MB stack; the loop does not.
    #[test]
    fn the_hovered_token_is_found_in_a_loop() {
        let found = std::thread::Builder::new()
            .stack_size(1 << 20)
            .spawn(|| {
                // `GreenNode::new`, not the builder: its cache hashes a node
                // by recursion.
                let mut green = rowan::GreenNode::new(
                    K::ParenthesizedExpression.raw(),
                    [NodeOrToken::Token(rowan::GreenToken::new(
                        K::Identifier.raw(),
                        "m",
                    ))],
                );
                for _ in 1..50_000 {
                    green = rowan::GreenNode::new(
                        K::ParenthesizedExpression.raw(),
                        [NodeOrToken::Node(green)],
                    );
                }
                let root = SyntaxNode::new_root(green);
                let found = token_at(&root, TextSize::from(0)).map(|t| t.text().to_owned());
                let missing = token_at(&root, TextSize::from(1));
                // Dropping a tree this deep recurses too (rowan's `Arc`s): leak it.
                std::mem::forget(root);
                (found, missing.is_none())
            })
            .map(|t| t.join());
        assert!(matches!(found, Ok(Ok((Some(ref m), true))) if m == "m"));
    }

    #[test]
    fn the_token_after_a_boundary_is_the_hovered_one() {
        // As `token_at_offset(..).right_biased()`: where `a.b` ends and `=`
        // starts, the `=`.
        let root = super::parse_memo("a.b=c").0.clone();
        let at = |o: u32| token_at(&root, TextSize::from(o)).map(|t| t.text().to_owned());
        assert_eq!(at(3).as_deref(), Some("="));
        assert_eq!(at(0).as_deref(), Some("a.b"));
        assert_eq!(at(5), None);
    }

    /// The grammar's `number`, byte for byte: what its regex accepts and what
    /// it does not.
    #[test]
    fn numbers_are_the_grammars() {
        for yes in [
            "0", "+1", "-12", "1.", "1.5", "-1.5e+3", "2E-1", "0x1F", "0XaB",
        ] {
            assert!(is_number(yes.as_bytes()), "{yes}");
        }
        for no in [
            "", "+", "-", ".5", "1e5", "1e+", "1.5.", "0x", "0xg", "1x", "1 ", "1e+3x", "x1",
        ] {
            assert!(!is_number(no.as_bytes()), "{no}");
        }
    }
}
