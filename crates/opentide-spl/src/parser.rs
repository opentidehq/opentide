//! SPL's grammar as functions over [`opentide_parse::Parser`]: the entry point, the pipeline and
//! its stages, and which rule a command's name leads to. The terms of a search and subsearches are
//! in `search`, expressions in `expr`, the stats family in `stats`, the commands of fields and rows
//! in `table`, and the others in `rest`.
//!
//! Proved (docs/internal/proofs.md): `read` reports no error exactly for the queries that
//! `crate::grammar` accepts, unless it says which limit it hit, or the text ends in a backslash with
//! nothing to escape, which is an error of its own.

pub(crate) mod expr;
mod rest;
mod search;
mod stats;
pub(crate) mod table;

#[cfg(verus_keep_ghost)]
use crate::grammar as g;
#[cfg(verus_keep_ghost)]
use crate::grammar::pipeline as gp;
use crate::lexer::lex;
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use opentide_parse::{
    CompletedMarker, Grammar, Input, Lexeme, Marker, Parse, Parser, TokenSet, build,
};
#[cfg(verus_keep_ghost)]
use opentide_parse::{
    Cursor, Tok, eof_of, group_follows, kinds_of, lemma_tokens_in, limited, tiled, tokens_of,
    unread,
};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// `source`'s lexemes. Trusted to be a function of the text (`lexemes_of`); that they tile it is
/// what `lex` proves.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == lexemes_of(source@),
        tiled(r@, source.spec_bytes()),
)]
fn lexemes(source: &str) -> Vec<Lexeme> {
    lex(source)
}

/// Nesting (groups, subsearches) deeper than this is one error: the floor
/// of `crates/opentide-analysis/tests/deep_queries.rs`, which tree-sitter
/// met and `NESTING_CEILING` caps.
#[verus_verify]
pub const MAX_DEPTH: u32 = 1_024;

/// The cost of one subsearch in levels of [`MAX_DEPTH`] (see `parser/search.rs`).
#[verus_verify]
pub(crate) const SUBSEARCH_WEIGHT_LEVELS: u32 = 4;

/// What the toolkit needs to know of SPL's kinds.
#[verus_spec(ensures
    GRAMMAR.eof.0 == K::EOF.code(),
    unread(GRAMMAR) == g::unread(),
)]
pub const GRAMMAR: Grammar = Grammar {
    eof: K::EOF.raw(),
    error: K::ERROR.raw(),
    trivia: K::set(&[K::WHITESPACE, K::COMMENT]),
    max_depth: MAX_DEPTH,
};

/// Where a pipeline is: the query, or the body of a `[ ... ]`.
#[verus_verify]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Context {
    Query,
    Subsearch,
}

/// Parses `source`: the lossless tree and its errors.
// unproved(rowan: a tree over what `read` gives)
pub fn parse(source: &str) -> (SyntaxNode, Parse) {
    let parse = read(source);
    (SyntaxNode::new_root(parse.green.clone()), parse)
}

/// Reads `source`: its errors say whether the grammar accepts the tokens of its lexemes.
#[verus_spec(r =>
    ensures
        verdict(r, source@, g::tokens(source@, lexemes_of(source@))),
)]
fn read(source: &str) -> Parse {
    let grammar = GRAMMAR;
    let input = Input::new(source, lexemes(source), grammar);
    proof! {
        lemma_tokens_in(source@, lexemes_of(source@), g::unread());
        reveal(lexed);
    }
    source_file(source, &input)
}

/// `SourceFile = Pipeline`, in a text that ends in no backslash.
#[verus_spec(r =>
    requires
        eof_of(*input).0 == K::EOF.code(),
        lexed(tokens_of(*input)),
    ensures
        verdict(r, source@, tokens_of(*input)),
)]
fn source_file(source: &str, input: &Input<'_>) -> Parse {
    let mut p = Parser::new(input);
    let root = p.start();
    pipeline(&mut p, Context::Query);
    if ends_in_an_escape(source, input) {
        p.error_with_advice(
            "the query ends in a backslash, which has nothing to escape: write it twice",
        );
    }
    end(&mut p, root, K::SOURCE_FILE);
    build(input, p.finish())
}

/// Whether the last word ends in a backslash that no pair took. Splunk refuses such a query
/// (`path=C:\dir\`, #5106); a blank after the backslash would save it, but what is deployed is the
/// query trimmed. Trusted to be a function of the text (`escapes_nothing`): Verus has no contract
/// for the text functions it calls.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == escapes_nothing(source@))]
fn ends_in_an_escape(source: &str, input: &Input<'_>) -> bool {
    let source = source.trim_end();
    source.ends_with('\\')
        && crate::lexer::escaped_at(source.as_bytes(), source.len())
        && input
            .lexemes()
            .iter()
            .rev()
            .find(|l| usize::from(l.range.start()) < source.len())
            .is_some_and(|l| {
                !matches!(
                    K::from_raw(l.kind),
                    K::COMMENT | K::STRING_TOKEN | K::ERROR_TOKEN
                )
            })
}

/// Whether the current token is the name `text` (no expected-set update).
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::exactly(p@.toks, p@.pos, text@),
)]
pub(super) fn at_name(p: &Parser<'_>, text: &str) -> bool {
    on(p, 0, K::IDENT) && p.current_text() == text
}

/// The longest word [`folded`] folds: past every keyword's and command's
/// length, so a longer one is a name in any case, and nothing is allocated.
const FOLDED_MAX: usize = 24;

/// A word in lower case, as [`folded`] gives it.
pub(crate) enum Folded<'a> {
    /// The word was in lower case, or is longer than any keyword.
    Same(&'a str),
    /// The lower case of a word of this many bytes.
    Short([u8; FOLDED_MAX], usize),
}

impl AsRef<str> for Folded<'_> {
    fn as_ref(&self) -> &str {
        match self {
            Self::Same(word) => word,
            // The bytes are a `str`'s with its ASCII letters in lower case.
            Self::Short(bytes, len) => bytes
                .get(..*len)
                .and_then(|bytes| std::str::from_utf8(bytes).ok())
                .unwrap_or_default(),
        }
    }
}

/// `word` in lower case: Splunk reads the names of commands, of `eval`'s
/// operators and of options in any case (#4691). The words of a search are
/// not among them: `and`, `or`, `not` and `in` are terms there.
pub(crate) fn folded(word: &str) -> Folded<'_> {
    if !word.bytes().any(|b| b.is_ascii_uppercase()) {
        return Folded::Same(word);
    }
    let mut bytes = [0; FOLDED_MAX];
    let Some(place) = bytes.get_mut(..word.len()) else {
        return Folded::Same(word);
    };
    place.copy_from_slice(word.as_bytes());
    place.make_ascii_lowercase();
    Folded::Short(bytes, word.len())
}

/// Whether the current token is the name `text` in any case.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::word(p@.toks, p@.pos, text@),
)]
pub(super) fn at_word(p: &Parser<'_>, text: &str) -> bool {
    on(p, 0, K::IDENT) && is(p.current_text(), text)
}

/// Opens a node and consumes the current token as `kind`, its first.
#[verus_spec(requires ready(*old(p)), ensures ready(*final(p)), final(p)@.steps(old(p)@))]
#[inline]
pub(super) fn begin(p: &mut Parser<'_>, kind: K) -> Marker {
    let m = p.start();
    p.bump_as(kind.raw());
    m
}

/// Closes the node as `node`.
#[verus_spec(requires ready(*old(p)), ensures ready(*final(p)), final(p)@ == old(p)@)]
#[inline]
pub(super) fn end(p: &mut Parser<'_>, m: Marker, node: K) -> CompletedMarker {
    m.complete(p, node.raw())
}

/// Consumes the current token as `kind`, in a node of `node`.
#[verus_spec(requires ready(*old(p)), ensures ready(*final(p)), final(p)@.steps(old(p)@))]
pub(super) fn leaf(p: &mut Parser<'_>, node: K, kind: K) -> CompletedMarker {
    let m = p.start();
    p.bump_as(kind.raw());
    m.complete(p, node.raw())
}

/// The kind of the `n`th token ahead.
#[verus_spec(r =>
    requires
        ready(*p),
        n < 0xffff,
    ensures
        forall|k: K, i: int|
            k != K::EOF && k != K::ERROR && i == p@.pos + n ==> p@.cut() || #[trigger] g::on(
                p@.toks,
                i,
                k,
            ) == (r == k),
        r != K::EOF && r != K::ERROR ==> p@.live() && g::on(p@.toks, p@.pos + n, r),
)]
pub(super) fn kind(p: &Parser<'_>, n: usize) -> K {
    proof! { reveal(lexed); }
    let kind = K::from_raw(p.nth(n));
    proof! {
        lemma_kinds();
    }
    kind
}

/// Whether the `n`th token ahead is a `kind`.
#[verus_spec(r =>
    requires
        ready(*p),
        n < 0xffff,
        kind != K::EOF,
    ensures
        r ==> p@.live() && g::on(p@.toks, p@.pos + n, kind),
        !r ==> p@.cut() || !g::on(p@.toks, p@.pos + n, kind),
)]
pub(super) fn on(p: &Parser<'_>, n: usize, kind: K) -> bool {
    proof! { reveal(lexed); }
    p.nth(n).0 == kind.raw().0
}

/// Consumes the current token if it is a `kind`.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        kind != K::EOF,
    ensures
        ready(*final(p)),
        r ==> old(p)@.live() && final(p)@.steps(old(p)@) && g::on(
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
pub(super) fn eat(p: &mut Parser<'_>, kind: K) -> bool {
    proof! { reveal(lexed); }
    p.eat(kind.raw())
}

/// Whether `text` is `word`, in any case. Trusted: Verus has no contract for the comparison.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == g::spells(text@, word@))]
#[inline]
pub(super) fn is(text: &str, word: &str) -> bool {
    text.eq_ignore_ascii_case(word)
}

/// `AND`, `OR` and `NOT` are reserved: they are no name, field or value.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::reserved(p@.toks, p@.pos),
)]
pub(super) fn reserved(p: &Parser<'_>) -> bool {
    if !on(p, 0, K::IDENT) {
        return false;
    }
    let word = p.current_text();
    word == "AND" || word == "OR" || word == "NOT"
}

/// `)`, `]`: consumed if it is there, else `missing` is an error and nothing
/// is consumed (an enclosing rule takes over at the stray token).
#[verus_spec(
    requires
        ready(*old(p)),
        kind != K::EOF,
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::then(old(p)@.toks, Some(old(p)@.pos), kind)),
)]
pub(super) fn close(p: &mut Parser<'_>, kind: K, missing: &str) {
    if !eat(p, kind) {
        p.error(missing);
    }
}

/// The kinds a stage that cannot be read is skipped to: in a query, and in a subsearch.
#[verus_spec(ensures forall|k: u16| #[trigger] PIPES@.contains(k) <==> k == K::PIPE.code())]
const PIPES: TokenSet = K::set(&[K::PIPE]);
#[verus_spec(
    ensures
        forall|k: u16| #[trigger] PIPE_OR_BRACKET@.contains(k) <==> k == K::PIPE.code() || k
            == K::R_BRACKET.code(),
)]
const PIPE_OR_BRACKET: TokenSet = K::set(&[K::PIPE, K::R_BRACKET]);

/// Whether the pipeline ends here: at the end of the query, and at the `]` of a subsearch.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        !r ==> p@.live() && !gp::ends(p@.toks, p@.pos, ctx is Subsearch),
        p@.cut() || r == gp::ends(p@.toks, p@.pos, ctx is Subsearch),
)]
fn at_end(p: &Parser<'_>, ctx: Context) -> bool {
    proof! {
        reveal(lexed);
    }
    let kind = p.current();
    kind.0 == K::EOF.raw().0 || matches!(ctx, Context::Subsearch) && kind.0 == K::R_BRACKET.raw().0
}

/// A pipeline: stages between pipes. A leading pipe is allowed; so is a
/// trailing one in the query (Splunk ignores an empty last stage), not in a
/// subsearch, and an empty stage anywhere else is an error.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(
            old(p)@,
            gp::pipeline(old(p)@.toks, old(p)@.pos, ctx is Subsearch),
        ),
    decreases old(p)@.left(), 45nat,
)]
pub(super) fn pipeline(p: &mut Parser<'_>, ctx: Context) {
    let m = p.start();
    let piped = eat(p, K::PIPE);
    first_stage(p, ctx, piped);
    stages(p, ctx);
    end(p, m, K::PIPELINE);
}

/// The stages after the first one, each with its pipe.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gp::stages(old(p)@.toks, old(p)@.pos, ctx is Subsearch)),
    decreases old(p)@.left(), 44nat,
)]
fn stages(p: &mut Parser<'_>, ctx: Context) {
    proof_decl! {
        let ghost begun = p@;
        let ghost t = p@.toks;
        let ghost whole = gp::stages(t, p@.pos, ctx is Subsearch);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            t == begun.toks,
            whole == gp::stages(t, begun.pos, ctx is Subsearch),
            p@.follows(begun),
            p@.level(begun),
            p@.left() <= begun.left(),
            p@.cut() || if p@.errors == begun.errors {
                whole == gp::stages(t, p@.pos, ctx is Subsearch)
            } else {
                p@.errors.len() > begun.errors.len() && whole is None
            },
        decreases p@.left(),
    ))]
    while !at_end(p, ctx) {
        stage(p, ctx);
    }
}

/// One pipe and the stage after it, which may be missing at the end of a query.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        !gp::ends(old(p)@.toks, old(p)@.pos, ctx is Subsearch),
    ensures
        ready(*final(p)),
        final(p)@.left() < old(p)@.left(),
        eats(final(p)@, old(p)@, gp::stage(old(p)@.toks, old(p)@.pos, ctx is Subsearch)),
    decreases old(p)@.left(), 43nat,
)]
fn stage(p: &mut Parser<'_>, ctx: Context) {
    if !eat(p, K::PIPE) {
        skip_unread(p, ctx);
    } else if !at_end(p, ctx) {
        command_stage(p, false);
    } else if matches!(ctx, Context::Subsearch) {
        p.error("missing a command after `|`");
    }
}

/// Something a stage cannot go on with: a stray `)` or `]`, a term after a command that takes none.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.halted || !g::on(old(p)@.toks, old(p)@.pos, K::PIPE) && !gp::ends(
            old(p)@.toks,
            old(p)@.pos,
            ctx is Subsearch,
        ),
    ensures
        ready(*final(p)),
        final(p)@.fails(old(p)@),
        old(p)@.halted || final(p)@.left() < old(p)@.left(),
)]
fn skip_unread(p: &mut Parser<'_>, ctx: Context) {
    proof! {
        reveal(lexed);
        lemma_kinds();
    }
    if matches!(ctx, Context::Subsearch) {
        p.err_until("unexpected token", PIPE_OR_BRACKET);
    } else {
        p.err_until("unexpected token", PIPES);
    }
}

/// The first stage. With no leading pipe, a query's first stage is search
/// terms (`tstats count` searches for the word `tstats`); after a pipe it is
/// a command. A subsearch's body runs a leading word as a command and takes
/// anything else as terms.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(
            old(p)@,
            gp::first_stage(old(p)@.toks, old(p)@.pos, ctx is Subsearch, piped),
        ),
    decreases old(p)@.left(), 44nat,
)]
fn first_stage(p: &mut Parser<'_>, ctx: Context, piped: bool) {
    let sub = matches!(ctx, Context::Subsearch);
    if at_end(p, ctx) {
        p.error("expected a command or a search");
    } else if sub && search::starts_bare_head(p) {
        search::bare_search(p);
    } else if sub || piped {
        command_stage(p, true);
    } else if at_word(p, "search") && !search::heads_comparison(p) {
        search::search_command(p);
    } else if on(p, 0, K::MACRO_TOKEN) && !search::goes_on_after_macro(p) {
        search::macro_call(p);
    } else {
        search::bare_search(p);
    }
}

/// A stage after a pipe: a command, or a macro that stands for one or for its start.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gp::command(old(p)@.toks, old(p)@.pos, first)),
    decreases old(p)@.left(), 43nat,
)]
fn command_stage(p: &mut Parser<'_>, first: bool) {
    if on(p, 0, K::MACRO_TOKEN) {
        if search::goes_on_after_macro(p) {
            search::macro_stage(p);
        } else {
            search::macro_call(p);
        }
    } else if on(p, 0, K::IDENT) && !reserved(p) {
        let name = p.current_text();
        named_command(p, name, first);
    } else if at_end(p, Context::Subsearch) || on(p, 0, K::PIPE) {
        // An empty stage: the error, with no empty node.
        p.error("expected a command");
    } else {
        p.err_until("expected a command", PIPE_OR_BRACKET);
    }
}

/// The command `name`, which is the current token.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::IDENT) && name@ == old(p)@.toks[old(p)@.pos].text,
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, gp::named(old(p)@.toks, old(p)@.pos, first)),
    decreases old(p)@.left(), 42nat,
)]
fn named_command(p: &mut Parser<'_>, name: &str, first: bool) {
    // Which words these are makes no difference here.
    verus_exec_expr! {{
        hide(crate::grammar::table::named);
        hide(crate::grammar::rest::named);
        hide(gp::filters);
        hide(gp::aggregates);
        hide(gp::charts);
        hide(gp::geo);
    }};
    if table::is_table_command(name) {
        table::command(p, name);
    } else if rest::is_rest_command(name) {
        rest::command(p, name, first);
    } else if is_filter_command(name) {
        filter_command(p, name);
    } else if is_stats_command(name) {
        stats::stats_command(p, name);
    } else {
        rest::catalog_or_unknown(p, name);
    }
}

/// Whether `word` is `search`, `where`, `eval`, `tstats` or `mstats`.
#[verus_spec(r => ensures r == gp::filters(word@))]
fn is_filter_command(word: &str) -> bool {
    is(word, "search")
        || is(word, "where")
        || is(word, "eval")
        || is(word, "tstats")
        || is(word, "mstats")
}

/// The command `name` of [`is_filter_command`], which is the current token.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || name@ == old(p)@.toks[old(p)@.pos].text,
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, gp::filter(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 41nat,
)]
fn filter_command(p: &mut Parser<'_>, name: &str) {
    if is(name, "search") {
        search::search_command(p);
    } else if is(name, "where") {
        expr::where_command(p);
    } else if is(name, "eval") {
        expr::eval_command(p);
    } else {
        stats::tstats_command(p);
    }
}

/// Whether `word` is a command of the stats family.
#[verus_spec(r => ensures r == gp::aggregates(word@))]
fn is_stats_command(word: &str) -> bool {
    is(word, "stats")
        || is(word, "timechart")
        || is(word, "chart")
        || is(word, "eventstats")
        || is(word, "streamstats")
        || is(word, "geostats")
        || is(word, "sistats")
        || is(word, "sichart")
        || is(word, "sitimechart")
}

/// Whether `word` is a command: one with a rule anywhere, or one the catalog
/// knows. Such a word starts a command, not a field, where both could.
#[verus_spec(r => ensures r == gp::known(word@))]
fn is_known_command(word: &str) -> bool {
    is_filter_command(word)
        || is_stats_command(word)
        || table::is_table_command(word)
        || rest::is_rest_command(word)
        || rest::is_catalogued(word)
}

// The contract: what the code above is proved against, with `crate::grammar`. Ghost only, erased
// from a normal build.
verus! {

broadcast use group_follows;

/// The lexemes of `source`: what `lexemes` returns.
pub uninterp spec fn lexemes_of(source: Seq<char>) -> Seq<Lexeme>;

/// Whether `source` ends in a backslash with nothing to escape: what `ends_in_an_escape` returns.
pub uninterp spec fn escapes_nothing(source: Seq<char>) -> bool;

/// What the errors of `parse` say of `source`, whose tokens are `t`.
pub open spec fn verdict(parse: Parse, source: Seq<char>, t: Seq<Tok>) -> bool {
    let accepted = gp::accepts(t) && !escapes_nothing(source);
    if parse.errors@.len() == 0 {
        // No error: the grammar accepts, whatever the limits did.
        accepted
    } else {
        // An error: the grammar refuses, or an error says which limit was hit.
        !accepted || limited(kinds_of(parse.errors@))
    }
}

/// No token has the kind that stands for the end.
#[verifier::opaque]
pub(crate) open spec fn lexed(t: Seq<Tok>) -> bool {
    forall|i: int| 0 <= i < t.len() ==> (#[trigger] t[i]).kind.0 != K::EOF.code()
}

/// What every rule needs, and keeps.
pub(crate) open spec fn ready(p: Parser<'_>) -> bool {
    p.wf() && p@.eof.0 == K::EOF.code() && lexed(p@.toks)
}

/// [`Cursor::reads`], of a rule that is never empty.
pub(crate) open spec fn eats(new: Cursor, old: Cursor, end: Option<int>) -> bool {
    &&& new.reads(old, end)
    &&& new.cut() || (end matches Some(e) ==> old.pos < e)
}

/// [`eats`] when the rule was `found` where the parser was, and else nothing done: a rule that
/// starts nowhere there says nothing, and leaves the error to its caller.
pub(crate) open spec fn tried(new: Cursor, old: Cursor, found: bool, end: Option<int>) -> bool {
    &&& new.follows(old)
    &&& new.level(old)
    &&& new.cut() || if found {
        eats(new, old, end)
    } else {
        new.pos == old.pos && new.errors == old.errors && end is None
    }
}

/// Two kinds with one number are one kind.
pub(crate) proof fn lemma_kinds()
    ensures
        forall|a: K, b: K| #[trigger] a.code() == #[trigger] b.code() ==> a == b,
{
}

} // verus!

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use opentide_parse::{debug_errors, debug_tree};

    pub(in crate::parser) fn render(source: &str) -> String {
        let (tree, parse) = parse(source);
        assert_eq!(tree.to_string(), source, "lossless");
        let mut out = debug_tree(&tree, |k: K| format!("{k:?}"));
        out.push_str("--\n");
        out.push_str(&debug_errors(&parse.errors, |k| {
            format!(
                "{:?}",
                <crate::syntax::Lang as rowan::Language>::kind_from_raw(k)
            )
        }));
        out
    }

    /// `lexemes_of` and `escapes_nothing` are functions of the text: what is asked twice is
    /// answered the same, and the end of a text is read as `ends_in_an_escape` says.
    #[test]
    fn the_trusted_reads_of_a_query_are_as_stated() {
        for (source, nothing) in [
            ("", false),
            ("a", false),
            ("\\", true),
            (r"path=C:\dir\", true),
            ("path=C:\\dir\\ \n\t", true),
            (r"path=C:\dir\\", false),
            (r"a\\\", true),
            (r#"a="b\\""#, false),
            (r"search a ```x\```", false),
            (r"a \b", false),
            // The last lexeme is an error, which says so itself.
            (r"a|a(`\", false),
            // Nor does the space after it speak for it.
            ("a|a(`\\\n", false),
        ] {
            let read = lexemes(source);
            assert_eq!(read, lex(source), "{source}");
            assert_eq!(read, lexemes(source), "{source}");
            let input = Input::new(source, read, GRAMMAR);
            assert_eq!(ends_in_an_escape(source, &input), nothing, "{source}");
        }
    }

    #[test]
    fn a_bare_search_is_terms_and_a_field_comparison() {
        let out = render("index=main error");
        assert!(out.contains("FIELD_VALUE@0..10"), "{out}");
        assert!(out.contains("BARE_SEARCH"), "{out}");
        assert!(out.ends_with("--\n"), "no errors: {out}");
    }

    /// `startswith` is an option only as `startswith=`, and a filter only in `transaction`.
    #[test]
    fn a_bare_startswith_is_an_argument_not_an_option() {
        for source in ["| dedup startswith host", "| transaction startswith host"] {
            let out = render(source);
            assert!(out.ends_with("--\n"), "{source}: {out}");
            assert!(!out.contains("COMMAND_OPTION"), "{source}: {out}");
        }
    }

    /// A command, an operator of an expression and an option are read in any
    /// case (#4691), each checked on a Splunk 10 search head: the tree is the
    /// lower-case search's, but for the text.
    #[test]
    fn the_case_of_a_command_an_operator_or_an_option_changes_no_tree() {
        let kinds = |source: &str| -> String {
            let out = render(source);
            assert!(out.ends_with("--\n"), "{source}: {out}");
            out.lines()
                .map(|line| line.split_once('"').map_or(line, |(head, _)| head))
                .collect::<Vec<_>>()
                .join("\n")
        };
        for (lower, other) in [
            ("| where (a > 0) AND (a < 2)", "| WHERE (a > 0) AND (a < 2)"),
            ("| eval a=1 | where a=1", "| Eval a=1 | wHeRe a=1"),
            ("| where a>0 and a<2 or b", "| where a>0 And a<2 oR b"),
            ("| where a>0 xor a>5", "| where a>0 XOR a>5"),
            ("| where not a=2", "| where Not a=2"),
            ("| where a IN (1, b-c)", "| where a in (1, b-c)"),
            ("| where a IN (1, 2)", "| where a In (1, 2)"),
            ("| where a like \"1%\"", "| where a Like \"1%\""),
            ("search index=a", "SEARCH index=a"),
            ("| search index=a", "| Search index=a"),
            ("a=1 [search index=b]", "a=1 [SEARCH index=b]"),
            ("| stats count by a", "| STATS count BY a"),
            (
                "| timechart span=1h count by a",
                "| TimeChart span=1h count by a",
            ),
            ("| geostats latfield=a count", "| GEOSTATS latfield=a count"),
            (
                "| tstats summariesonly=t count from datamodel=A.B where a=1 by prefix(c=)",
                "| TSTATS SummariesOnly=t count FROM DATAMODEL=A.B WHERE a=1 BY PREFIX(c=)",
            ),
            (
                "| mstats avg(prefix(c=)) where a=1",
                "| MSTATS avg(Prefix(c=)) where a=1",
            ),
            ("| table a b", "| TABLE a b"),
            ("| fields - a", "| FIELDS - a"),
            ("| sort - a", "| SORT - a"),
            ("| rename a as b", "| RENAME a AS b"),
            (
                "| dedup a keepevents=true sortby b",
                "| DEDUP a KEEPEVENTS=true SORTBY b",
            ),
            ("| dedup keepempty=t a", "| dedup KeepEmpty=t a"),
            ("| rex field=a-b \"x\"", "| REX FIELD=a-b \"x\""),
            ("| makemv delim=\",\" a", "| MAKEMV DELIM=\",\" a"),
            ("| join a [search b=1]", "| JOIN a [Search b=1]"),
            ("| lookup t a output b", "| LOOKUP t a OUTPUT b"),
            ("| inputlookup t where a=1", "| INPUTLOOKUP t WHERE a=1"),
            ("| foreach a [eval b=1]", "| FOREACH a [EVAL b=1]"),
            (
                "| makeresults | union [makeresults]",
                "| MAKERESULTS | UNION [MakeResults]",
            ),
            (
                "| transaction a startswith=(b=1)",
                "| TRANSACTION a STARTSWITH=(b=1)",
            ),
            ("| convert ctime(a.*) as b", "| CONVERT ctime(a.*) as b"),
        ] {
            assert_eq!(kinds(lower), kinds(other), "{other}");
        }
    }

    /// A word that is a keyword in one case only stays a name, or a term, in
    /// the others: a field, and the words of a search, whose booleans and `IN`
    /// Splunk reads in upper case alone.
    #[test]
    fn a_name_spelled_like_a_keyword_is_still_a_name() {
        for source in [
            "| table And, or, a",
            "| dedup KeepEvents",
            "| makemv DELIM",
            "| tstats count by Prefix",
            "| tstats SummariesOnly",
            "| where in=1",
            "| where Like=1",
            "| stats count by Not",
        ] {
            let out = render(source);
            assert!(out.ends_with("--\n"), "{source}: {out}");
            assert!(out.contains("IDENT@"), "{source}: {out}");
        }
        let out = render("a=1 And b=2 or c in (1, 2)");
        assert!(!out.contains("SEARCH_BOOLEAN"), "{out}");
        assert!(!out.contains("IN_CLAUSE"), "{out}");
        // A parenthesis that touches the word makes it a call, as in Splunk.
        for word in ["NOT", "not", "Not"] {
            assert!(
                render(&format!("| where {word}(a=2)")).contains("FUNCTION_CALL"),
                "{word}"
            );
            for blank in [" ", "\n", "```c```"] {
                let out = render(&format!("| where b=1 AND {word}{blank}(a=2)"));
                assert!(
                    out.contains("UNARY_EXPR") && !out.contains("FUNCTION_CALL"),
                    "{out}"
                );
                assert!(out.ends_with("--\n"), "{out}");
            }
        }
    }

    /// A word up to the length a keyword can have is folded, a longer one is
    /// left, and no command is as long.
    #[test]
    fn a_word_is_folded_up_to_the_longest_keyword() {
        assert!(
            crate::Catalog::cached()
                .commands
                .iter()
                .all(|command| command.name.len() < FOLDED_MAX)
        );
        let longer = "A".repeat(FOLDED_MAX + 1);
        assert_eq!(folded(&longer).as_ref(), longer);
        for len in [0, 1, FOLDED_MAX] {
            let (upper, lower) = ("A".repeat(len), "a".repeat(len));
            assert_eq!(folded(&upper).as_ref(), lower);
            assert_eq!(folded(&lower).as_ref(), lower);
        }
        assert_eq!(folded("É_Ab").as_ref(), "É_ab");
    }

    /// `in(field, values)` is a function of eval, whose arguments are
    /// expressions; only the operator's list holds search words. Each is
    /// accepted by a Splunk 10 search head.
    #[test]
    fn in_at_the_start_of_an_operand_is_a_call() {
        for source in [
            "| eval x=if(in(a,-1,-2),1,2)",
            "| eval x=if(IN(a,-1,-2),1,2)",
            "| where in(a, -1, 2+1)",
            "| where In(a*2, 4)",
            "| where NOT in(a, -1)",
            "| where not in(a, -1)",
            "| where b=1 AND in(a, -1)",
            "| where b=1 xor in(a, -1)",
            "| where (in(a, b-1))",
            "| stats count(eval(in(a, -1)))",
        ] {
            let out = render(source);
            assert!(out.ends_with("--\n"), "{source}: {out}");
            assert!(out.contains("FUNCTION_CALL@"), "{source}: {out}");
            assert!(!out.contains("EXPR_LIST@"), "{source}: {out}");
        }
        for source in [
            "| where a in (b-c, d*2)",
            "| where a IN (b-c, d*2)",
            "| where in in (b-c, d*2)",
            "| where lower(a) in (b-c, d*2)",
            "| where \"a\" in (b-c, d*2)",
            "| where `m` in (b-c, d*2)",
            "| eval x=if(a in (b-c, d*2),1,2)",
        ] {
            let out = render(source);
            assert!(out.ends_with("--\n"), "{source}: {out}");
            assert!(out.contains("EXPR_LIST@"), "{source}: {out}");
        }
    }

    /// Only `tstats` and `mstats` read `prefix(` in lower case: the lexer and
    /// the parser agree on where.
    #[test]
    fn prefix_in_lower_case_is_a_call_outside_tstats() {
        let out = render("| stats values(prefix(c))");
        assert!(out.ends_with("--\n"), "{out}");
        assert!(!out.contains("PREFIX_CLAUSE@"), "{out}");
        assert!(render("| stats values(PREFIX(c))").contains("PREFIX_CLAUSE@"));
        assert!(!render("| stats count by prefix(c)").ends_with("--\n"));
    }

    /// `OR` and `XOR` are one level, read left to right; `AND` binds tighter.
    #[test]
    fn xor_has_the_precedence_of_or() {
        let out = render("| where a OR b XOR c");
        assert_eq!(out.matches("BIN_EXPR@").count(), 1, "{out}");
        let out = render("| where a AND b XOR c");
        assert_eq!(out.matches("BIN_EXPR@").count(), 2, "{out}");
        assert!(out.contains("BIN_EXPR@8..15"), "{out}");
        assert!(!render("| where a XOR").ends_with("--\n"));
    }

    #[test]
    fn deep_nesting_is_one_error_not_a_stack_overflow() {
        let n = 5_000;
        let source = format!("{}a{}", "(".repeat(n), ")".repeat(n));
        let (tree, parse) = parse(&source);
        assert_eq!(tree.to_string(), source);
        assert_eq!(parse.errors.len(), 1, "{:?}", parse.errors);
    }
}
