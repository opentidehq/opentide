//! Search terms: what the base search, `search`, a subsearch and (later)
//! `tstats ... where` share. Adjacent terms are ANDed; `AND` and `OR` sit
//! between two terms and `NOT` before one; the parse is flat, because it only
//! has to accept what Splunk accepts (`grammar.js`: `search_expression`).

use super::{Context, SUBSEARCH_WEIGHT_LEVELS, at, at_name, close, leaf, pipeline};
#[cfg(verus_keep_ghost)]
use super::{ready, tried};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::syntax::SyntaxKind as K;
use opentide_parse::{CompletedMarker, Parser, TokenSet};
use vstd::prelude::*;

/// A word that can name a field in a search comparison.
const FIELD_WORDS: TokenSet = K::set(&[
    K::IDENT,
    K::NUMBER_TOKEN,
    K::STRING_TOKEN,
    K::GLOB_TOKEN,
    K::FIELD_WORD,
    K::SEARCH_WORD_TOKEN,
    K::CALL_WORD,
]);
/// What can be compared (`=`, `<`, ...) with a field and a value.
const COMPARISONS: TokenSet = K::set(&[K::EQ, K::NE, K::LT, K::GT, K::LE, K::GE]);
/// Splunk parses these too, with or without a term on either side.
const LOOSE: TokenSet = K::set(&[K::EQ2, K::LT_GT, K::EQ_GT, K::EQ_LT, K::BANG_TILDE]);
/// What starts a term.
const TERM_START: TokenSet = K::set(&[
    K::IDENT,
    K::NUMBER_TOKEN,
    K::STRING_TOKEN,
    K::GLOB_TOKEN,
    K::FIELD_WORD,
    K::SEARCH_WORD_TOKEN,
    K::CALL_WORD,
    K::MACRO_TOKEN,
    K::L_PAREN,
    K::L_BRACKET,
]);
/// What a comparison's value can be.
const VALUE: TokenSet = K::set(&[
    K::IDENT,
    K::NUMBER_TOKEN,
    K::STRING_TOKEN,
    K::GLOB_TOKEN,
    K::FIELD_WORD,
    K::SEARCH_WORD_TOKEN,
    K::CALL_WORD,
    K::MACRO_TOKEN,
]);

/// The upper-case boolean operators, reserved in search: `a AND OR b` is an
/// error, and lower-case `and`, `or` and `not` are plain terms.
fn boolean(p: &Parser<'_>) -> Option<K> {
    if p.current() != K::IDENT.raw() {
        return None;
    }
    match p.current_text() {
        "AND" => Some(K::AND_KW),
        "OR" => Some(K::OR_KW),
        "NOT" => Some(K::NOT_KW),
        _ => None,
    }
}

/// A `TERM(`, `CASE(` or `PREFIX(`.
fn directive(p: &Parser<'_>) -> Option<(K, K)> {
    if p.current() != K::IDENT.raw() {
        return None;
    }
    match p.current_text() {
        "TERM" => Some((K::TERM_CLAUSE, K::TERM_KW)),
        "CASE" => Some((K::CASE_CLAUSE, K::CASE_KW)),
        _ => None,
    }
}

/// Whether the current token starts a search term (a reserved boolean does
/// not).
fn starts_term(p: &Parser<'_>) -> bool {
    let kind = p.current();
    (TERM_START.contains(kind) || LOOSE.contains(kind)) && boolean(p).is_none()
}

/// Whether a macro at the current token is followed by more terms (then the
/// stage is a search that starts with the macro; alone, it is the stage).
pub(super) fn more_terms_after_macro(p: &Parser<'_>) -> bool {
    let next = p.nth(1);
    TERM_START.contains(next) || LOOSE.contains(next) || {
        next == K::IDENT.raw() && matches!(p.nth_text(1), "AND" | "OR" | "NOT")
    }
}

/// Whether a subsearch body that starts here is search terms, not a command:
/// anything but a bare name or a macro (`[ foo ... ]` runs `foo`; `[ a=1 ]`
/// searches).
pub(super) fn starts_bare_head(p: &Parser<'_>) -> bool {
    let kind = p.current();
    if boolean(p) == Some(K::NOT_KW) || directive(p).is_some() {
        return true;
    }
    // A macro followed by more terms starts a search; alone it is a command.
    if kind == K::MACRO_TOKEN.raw() && more_terms_after_macro(p) {
        return true;
    }
    if kind == K::IDENT.raw() {
        if super::rest::is_known_command(super::folded(p.current_text()).as_ref()) {
            return false;
        }
        let next = p.nth(1);
        return COMPARISONS.contains(next)
            || LOOSE.contains(next)
            || (next == K::IDENT.raw() && p.nth_text(1) == "IN" && p.nth(2) == K::L_PAREN.raw());
    }
    kind != K::MACRO_TOKEN.raw() && starts_term(p) && boolean(p).is_none()
}

/// `search [expression]`.
pub(super) fn search_command(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump_as(K::SEARCH_KW.raw());
    if starts_term(p) || boolean(p).is_some() {
        search_expression(p, K::SEARCH_EXPRESSION, false, false);
    }
    m.complete(p, K::SEARCH_COMMAND.raw());
}

/// Terms with no `search` keyword. A query's first stage may start with a
/// bare word (`error`, `tstats count`); a subsearch's may not.
pub(super) fn bare_search(p: &mut Parser<'_>) {
    search_expression(p, K::BARE_SEARCH, false, false);
}

/// `NOT`s and terms, `AND` and `OR` between them, as the children of one
/// node of `kind`.
///
/// A comma after a term is a separator that Splunk skips: ESCU's
/// `(a="x" b="y", c="z")` (#4030), `index=a, b=c` (#5106). Outside a group
/// (`commas` is false), one that glues a word to a comparison's value is an error ([`in_a_word`]).
fn search_expression(p: &mut Parser<'_>, kind: K, stop_by: bool, commas: bool) {
    let m = p.start();
    let mut first = true;
    let mut after_operator = false;
    loop {
        // `by` is a term when nothing precedes it (`where by x` searches for
        // the word), and ends the terms otherwise.
        if stop_by && !first && !after_operator && at_by(p) {
            break;
        }
        let operator = boolean(p);
        match operator {
            Some(K::NOT_KW) => {
                boolean_node(p, K::NOT_KW);
                while boolean(p) == Some(K::NOT_KW) {
                    boolean_node(p, K::NOT_KW);
                }
                if !starts_term(p) {
                    p.error("expected a search term after `NOT`");
                    break;
                }
            }
            Some(op) => {
                if first {
                    p.err_and_bump("expected a search term before the operator");
                } else {
                    boolean_node(p, op);
                }
                if !starts_term(p) && boolean(p) != Some(K::NOT_KW) {
                    p.error("expected a search term");
                    break;
                }
                after_operator = true;
                continue;
            }
            None => {}
        }
        let Some(term) = term(p, stop_by) else {
            if !first || boolean(p).is_some() {
                p.error("expected a search term");
            }
            break;
        };
        first = false;
        after_operator = false;
        while p.current() == K::COMMA.raw() {
            let glued = !commas && term == Term::Comparison && in_a_word(p);
            p.bump();
            if glued {
                p.error_with_advice(
                    "a comma makes no list (write `field IN (a, b)`): expected a space",
                );
            }
        }
        if !(starts_term(p) || boolean(p).is_some()) || (stop_by && at_by(p)) {
            break;
        }
    }
    m.complete(p, kind.raw());
}

/// Whether the comma at the current token glues a word to the token before it. After a comparison
/// that is an error: Splunk refuses `a=x,b=y`, and reads `a=x,b` as `a=x` and the word `b`, or, when
/// it is the whole search, as `a="x,b"`. Its author meant a list. Between two words (`error,fatal`)
/// the comma is a separator like any other (#5116).
fn in_a_word(p: &Parser<'_>) -> bool {
    p.touches_previous()
        && p.touches(0)
        && [
            K::IDENT,
            K::NUMBER_TOKEN,
            K::GLOB_TOKEN,
            K::FIELD_WORD,
            K::SEARCH_WORD_TOKEN,
            K::CALL_WORD,
        ]
        .iter()
        .any(|k| k.raw() == p.nth(1))
        && !matches!(p.nth_text(1), "AND" | "OR" | "NOT")
}

/// `by`, which ends the `where` of a `tstats` (any case).
fn at_by(p: &Parser<'_>) -> bool {
    p.current() == K::IDENT.raw() && p.current_text().eq_ignore_ascii_case("by")
}

/// Whether a search expression can start at the current token.
pub(super) fn starts_expression(p: &Parser<'_>) -> bool {
    starts_term(p) || boolean(p).is_some()
}

/// A search expression: terms to the end of the stage.
pub(super) fn search_expression_plain(p: &mut Parser<'_>) {
    search_expression(p, K::SEARCH_EXPRESSION, false, false);
}

/// A search expression that stops at `by` (tstats's `where`).
pub(super) fn search_expression_before_by(p: &mut Parser<'_>) {
    search_expression(p, K::SEARCH_EXPRESSION, true, false);
}

fn boolean_node(p: &mut Parser<'_>, kind: K) {
    leaf(p, K::SEARCH_BOOLEAN, kind);
}

/// What [`term`] read.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Term {
    /// `field=value`, or another operator and one value.
    Comparison,
    Other,
}

/// One search term; `false` when the current token starts none.
fn term(p: &mut Parser<'_>, stop_by: bool) -> Option<Term> {
    if let Some((node, keyword)) = directive(p) {
        let m = p.start();
        p.bump_as(keyword.raw());
        raw_arguments(p);
        m.complete(p, node.raw());
        return Some(Term::Other);
    }
    if at_name(p, "IN") {
        p.error_with_advice("expected a field");
        value_atom(p);
        return Some(Term::Other);
    }
    match p.current() {
        k if k == K::L_PAREN.raw() => group(p),
        k if k == K::L_BRACKET.raw() => {
            subsearch(p);
        }
        k if k == K::MACRO_TOKEN.raw() => macro_call(p),
        k if LOOSE.contains(k) => {
            // A comparison with no field: `==1`.
            let m = p.start();
            p.bump();
            optional_value(p, stop_by);
            m.complete(p, K::FIELD_VALUE.raw());
        }
        k if TERM_START.contains(k) => {
            let atom = atom(p);
            if FIELD_WORDS.contains(atom.kind_token) && after_field(p, atom.node, stop_by) {
                return Some(Term::Comparison);
            }
        }
        _ => return None,
    }
    Some(Term::Other)
}

/// What a search term's first token became.
struct Atom {
    node: CompletedMarker,
    kind_token: rowan::SyntaxKind,
}

/// A name, number, string, wildcard or other word, as its node. The kind
/// returned is the lexed one, which says whether it can name a field.
fn atom(p: &mut Parser<'_>) -> Atom {
    let lexed = p.current();
    let node = value_atom(p);
    Atom {
        node,
        kind_token: lexed,
    }
}

/// A leaf node for the current token, which must be one of [`VALUE`] or
/// [`FIELD_WORDS`].
fn value_atom(p: &mut Parser<'_>) -> CompletedMarker {
    let kind = p.current();
    let node = if kind == K::IDENT.raw() {
        K::IDENTIFIER
    } else if kind == K::NUMBER_TOKEN.raw() {
        K::NUMBER
    } else if kind == K::STRING_TOKEN.raw() {
        K::STR
    } else if kind == K::GLOB_TOKEN.raw() {
        K::GLOB
    } else if kind == K::MACRO_TOKEN.raw() {
        K::MACRO_CALL
    } else {
        K::SEARCH_WORD
    };
    let m = p.start();
    let mut end = p.current_range().map(|range| range.end());
    p.bump();
    if kind == K::GLOB_TOKEN.raw() {
        // `*GetCurrent()*`: Splunk reads the empty parentheses glued to a
        // wildcard as part of the term, and the word glued after them (ESCU's
        // `Processes.process=*GetCurrent()*`, #4030). The lexer cuts the word
        // at the `(`, and `a=x()` reads as a call word; a `(` that holds
        // something (`*x(y*`) is still a group, and still unbalanced.
        while p.current() == K::L_PAREN.raw()
            && p.nth(1) == K::R_PAREN.raw()
            && end.is_some()
            && p.current_range().map(|range| range.start()) == end
            && p.touches(0)
        {
            p.bump();
            end = p.current_range().map(|range| range.end());
            p.bump();
            let tail = p.current();
            if p.current_range().map(|range| range.start()) == end
                && [
                    K::GLOB_TOKEN,
                    K::IDENT,
                    K::FIELD_WORD,
                    K::SEARCH_WORD_TOKEN,
                    K::NUMBER_TOKEN,
                ]
                .iter()
                .any(|k| k.raw() == tail)
            {
                end = p.current_range().map(|range| range.end());
                p.bump();
            }
        }
    }
    m.complete(p, node.raw())
}

/// After a word that can be a field: a comparison, `IN (...)`, or nothing
/// (the word is a term). Returns whether it was a comparison.
fn after_field(p: &mut Parser<'_>, field: CompletedMarker, stop_by: bool) -> bool {
    let next = p.current();
    if COMPARISONS.contains(next) {
        let field = wrap_field(p, field);
        let m = field.precede(p);
        p.bump();
        if VALUE.contains(p.current()) && boolean(p).is_none() && !at_name(p, "IN") {
            let rhs = p.start();
            value_atom(p);
            rhs.complete(p, K::FIELD_VALUE_RHS.raw());
        } else if at(p, K::L_PAREN) {
            let rhs = p.start();
            value_list(p);
            rhs.complete(p, K::FIELD_VALUE_RHS.raw());
        } else {
            p.error("missing the value of the comparison");
        }
        m.complete(p, K::FIELD_VALUE.raw());
        return true;
    } else if LOOSE.contains(next) {
        let field = wrap_field(p, field);
        let m = field.precede(p);
        p.bump();
        optional_value(p, stop_by);
        m.complete(p, K::FIELD_VALUE.raw());
        return true;
    } else if at_name(p, "IN") {
        // After a word that can be a field, `IN` is a keyword: it wants its list.
        let field = wrap_field(p, field);
        let m = field.precede(p);
        p.bump_as(K::IN_KW.raw());
        if at(p, K::L_PAREN) {
            search_value_list(p);
        } else if at(p, K::MACRO_TOKEN) {
            // A macro that expands to the list: ESCU's
            // `dest_ip IN `non_public_ip_blocks``.
            macro_call(p);
        } else {
            p.error("expected `(` after `IN`");
        }
        m.complete(p, K::IN_CLAUSE.raw());
    }
    false
}

/// The word that is compared, as a `FIELD_REF`.
fn wrap_field(p: &mut Parser<'_>, field: CompletedMarker) -> CompletedMarker {
    field.precede(p).complete(p, K::FIELD_REF.raw())
}

/// A loose comparison's value, if there is one.
fn optional_value(p: &mut Parser<'_>, stop_by: bool) {
    // A directive after a loose operator is a term of its own, and so is the
    // `by` that ends a tstats where.
    if VALUE.contains(p.current())
        && boolean(p).is_none()
        && directive(p).is_none()
        && !(stop_by && at_by(p))
    {
        let rhs = p.start();
        value_atom(p);
        rhs.complete(p, K::FIELD_VALUE_RHS.raw());
    }
}

/// `( a, "b" c )`: one or more values, one comma at most between two.
pub(super) fn value_list(p: &mut Parser<'_>) {
    value_list_with(p, false);
}

/// A search's `IN` list, which may start with a comma and end in one: Splunk's
/// search reads `x IN ("a*", "b*", )` and `x IN (, "a*", "b*")` (ESCU's osquery
/// and certify searches, #4030). `where` and `eval` read neither.
fn search_value_list(p: &mut Parser<'_>) {
    value_list_with(p, true);
}

fn value_list_with(p: &mut Parser<'_>, search: bool) {
    let m = p.start();
    p.bump();
    // `IN (, "a")`: the one comma before the first value.
    if search {
        p.eat(K::COMMA.raw());
    }
    let mut any = false;
    loop {
        let comma = any && p.eat(K::COMMA.raw());
        if VALUE.contains(p.current()) && boolean(p).is_none() {
            value_atom(p);
            any = true;
        } else {
            if comma && !(search && at(p, K::R_PAREN)) {
                p.error("expected a value after the comma");
            }
            break;
        }
    }
    if !any {
        p.error("expected a value");
    }
    close(p, K::R_PAREN, "missing `)`");
    m.complete(p, K::VALUE_LIST.raw());
}

/// The value of `transaction`'s `startswith=` or `endswith=`, a search
/// filter: `(EventCode=4781)`, `event="post_request"`. `false` when it is
/// neither, and the value is an option's (`"text"`, `eval(...)`).
pub(super) fn filter_value(p: &mut Parser<'_>) -> bool {
    if at(p, K::L_PAREN) {
        group(p);
        true
    } else if FIELD_WORDS.contains(p.current())
        && p.current() != K::STRING_TOKEN.raw()
        && COMPARISONS.contains(p.nth(1))
    {
        let field = atom(p);
        after_field(p, field.node, false);
        true
    } else {
        false
    }
}

/// `( terms )`.
fn group(p: &mut Parser<'_>) {
    if !p.enter() {
        return;
    }
    let m = p.start();
    p.bump();
    if starts_term(p) || boolean(p).is_some() {
        search_expression(p, K::SEARCH_EXPRESSION, false, true);
    } else {
        p.error("expected a search term");
    }
    close(p, K::R_PAREN, "missing `)`");
    m.complete(p, K::SEARCH_GROUP.raw());
    p.exit();
}

/// How many levels of `max_depth` a subsearch costs: a level of it is
/// a pipeline, a stage, a command and a term, a few KB of stack in a debug
/// build, so a 1 MB stack holds fewer of them than of groups.
const SUBSEARCH_WEIGHT: u32 = SUBSEARCH_WEIGHT_LEVELS;

/// `[ pipeline ]`; `None` when a limit is hit. Trusted: the pipeline has no reader yet
/// ([`g::subsearch`]).
#[verus_verify(external_body)]
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::L_BRACKET),
    ensures
        ready(*final(p)),
        tried(final(p)@, old(p)@, r is Some, g::subsearch(old(p)@.toks, old(p)@.pos)),
        r is None ==> final(p)@.cut(),
)]
pub(super) fn subsearch(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    for entered in 0..SUBSEARCH_WEIGHT {
        if !p.enter() {
            for _ in 0..entered {
                p.exit();
            }
            return None;
        }
    }
    let m = p.start();
    p.bump();
    pipeline(p, Context::Subsearch);
    close(p, K::R_BRACKET, "missing `]`");
    let done = m.complete(p, K::SUBSEARCH.raw());
    for _ in 0..SUBSEARCH_WEIGHT {
        p.exit();
    }
    Some(done)
}

pub(super) fn macro_call(p: &mut Parser<'_>) {
    leaf(p, K::MACRO_CALL, K::MACRO_TOKEN);
}

/// The `(` and the raw text of a directive, and its `)` when it has one
/// (`TERM(EventID=4688` before a pipe is accepted, as Splunk does).
fn raw_arguments(p: &mut Parser<'_>) {
    if !p.eat(K::L_PAREN.raw()) {
        p.error("expected `(` after the directive");
        return;
    }
    if at(p, K::TERM_TEXT_TOKEN) {
        leaf(p, K::TERM_TEXT, K::TERM_TEXT_TOKEN);
    } else if at(p, K::MACRO_TOKEN) {
        // Splunk expands the macro before it reads the directive.
        macro_call(p);
    }
    p.eat(K::R_PAREN.raw());
}

#[cfg(test)]
mod tests {
    use super::super::tests::render;

    #[test]
    fn a_directive_takes_a_macro_alone() {
        for directive in ["TERM", "CASE", "PREFIX"] {
            let out = render(&format!("search {directive}(`ip(1)`) a"));
            assert!(out.ends_with("--\n"), "{out}");
            assert_eq!(out.matches("MACRO_CALL@").count(), 1, "{out}");
        }
    }

    #[test]
    fn terms_booleans_and_groups() {
        let out = render("search a AND (b OR c) NOT d");
        assert!(out.ends_with("--\n"), "{out}");
        assert_eq!(out.matches("SEARCH_BOOLEAN@").count(), 3, "{out}");
        assert_eq!(out.matches("SEARCH_GROUP@").count(), 1, "{out}");
    }

    #[test]
    fn comparisons_in_and_directives() {
        let out = render(r#"app IN ("a", "b") TERM(x=y) a==b c>=1 CASE(Ab"#);
        assert!(out.ends_with("--\n"), "{out}");
        for node in [
            "IN_CLAUSE",
            "VALUE_LIST",
            "TERM_CLAUSE",
            "TERM_TEXT",
            "CASE_CLAUSE",
        ] {
            assert!(out.contains(node), "{node} in {out}");
        }
        assert_eq!(out.matches("FIELD_VALUE@").count(), 2, "{out}");
    }

    #[test]
    fn in_takes_a_macro_that_expands_to_the_list() {
        // ESCU: `NOT (All_Traffic.dest_ip IN `non_public_ip_blocks`)`.
        let out = render("x=1 NOT (dest_ip IN `non_public_ip_blocks` OR dest IN `m`)");
        assert!(out.ends_with("--\n"), "{out}");
        assert_eq!(out.matches("IN_CLAUSE@").count(), 2, "{out}");
        assert_eq!(out.matches("MACRO_CALL@").count(), 2, "{out}");
        assert!(render("x IN y").contains("expected `(` after `IN`"));
    }

    #[test]
    fn a_subsearch_runs_a_leading_word_as_a_command() {
        let out = render("a [ foo b | c ] [ x=1 ]");
        assert_eq!(out.matches("UNKNOWN_COMMAND@").count(), 2, "{out}");
        assert_eq!(out.matches("BARE_SEARCH@").count(), 2, "{out}");
    }

    /// A command the grammar knows runs in a subsearch even where its word could be a field:
    /// `[ head=5 ]` is `head`, not the term `head=5`; an unknown word before `=` is a field.
    #[test]
    fn a_known_command_before_a_comparison_in_a_subsearch_is_the_command() {
        let out = render("a [ head=5 ]");
        assert_eq!(out.matches("BARE_SEARCH@").count(), 1, "{out}");
        assert_eq!(out.matches("FIELD_VALUE@").count(), 0, "{out}");
        let out = render("a [ hed=5 ]");
        assert_eq!(out.matches("BARE_SEARCH@").count(), 2, "{out}");
        assert_eq!(out.matches("FIELD_VALUE@").count(), 1, "{out}");
    }

    /// The word after `*x()` is the term's only when glued to the `)`: after a space it is a
    /// term of its own.
    #[test]
    fn only_a_word_glued_after_empty_parentheses_is_the_terms() {
        let glued = render("a=*x()y b");
        let apart = render("a=*x() y");
        assert!(glued.ends_with("--\n"), "{glued}");
        assert!(apart.ends_with("--\n"), "{apart}");
        assert!(glued.contains("GLOB@2..7"), "{glued}");
        assert!(glued.contains("IDENT@8..9 \"b\""), "{glued}");
        assert!(apart.contains("GLOB@2..6"), "{apart}");
        assert!(apart.contains("IDENTIFIER@7..8"), "{apart}");
    }

    #[test]
    fn a_missing_close_is_one_error() {
        let out = render("a (b");
        assert!(out.contains("missing `)`"), "{out}");
    }
}
