//! The grammar of `leql.ungram` as functions over [`opentide_parse::Parser`].
//!
//! NOT binds tightest, then AND (written or implied), then OR. A run of ANDs and a run of ORs is
//! each one flat node. Only a group recurses, through [`Parser::enter`].
//!
//! Verus: out of scope (rule 1): the grammar, held by the conformance test against
//! `leql.ungram`, the corpus and the fuzz test

use crate::lexer::{FAMILIES, KEY_FUNCTIONS, lex};
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use crate::tiling::input;
use opentide_parse::{CompletedMarker, Grammar, Parse, Parser, build};

/// Nesting deeper than this is one error: the floor every new language keeps.
pub(crate) const MAX_DEPTH: u32 = 1_000;

/// The toolkit's kinds for LEQL.
pub(crate) const GRAMMAR: Grammar = Grammar {
    eof: K::EOF.raw(),
    error: K::ERROR.raw(),
    trivia: K::set(&[K::WHITESPACE]),
    max_depth: MAX_DEPTH,
};

/// The clause names, each with the kind it is read as and its node, in Rapid7's order.
pub(crate) const CLAUSES: [(&str, K, K); 9] = [
    ("from", K::FROM_KW, K::FROM_CLAUSE),
    ("select", K::SELECT_KW, K::SELECT_CLAUSE),
    ("where", K::WHERE_KW, K::WHERE_CLAUSE),
    ("groupby", K::GROUPBY_KW, K::GROUPBY_CLAUSE),
    ("calculate", K::CALCULATE_KW, K::CALCULATE_CLAUSE),
    ("having", K::HAVING_KW, K::HAVING_CLAUSE),
    ("sort", K::SORT_KW, K::SORT_CLAUSE),
    ("limit", K::LIMIT_KW, K::LIMIT_CLAUSE),
    ("timeslice", K::TIMESLICE_KW, K::TIMESLICE_CLAUSE),
];

/// The `calculate` functions that take no key.
pub(crate) const BARE_FUNCTIONS: [&str; 2] = ["count", "bytes"];

/// The kind of each family word, in [`FAMILIES`]' order.
const FAMILY_KINDS: [K; 12] = [
    K::IN_KW,
    K::IIN_KW,
    K::CONTAINS_KW,
    K::ICONTAINS_KW,
    K::STARTS_WITH_KW,
    K::ISTARTS_WITH_KW,
    K::CONTAINS_ANY_KW,
    K::ICONTAINS_ANY_KW,
    K::CONTAINS_ALL_KW,
    K::ICONTAINS_ALL_KW,
    K::STARTS_WITH_ANY_KW,
    K::ISTARTS_WITH_ANY_KW,
];

/// Parses `source`.
pub(crate) fn parse(source: &str) -> (SyntaxNode, Parse) {
    let input = input(source, lex(source), K::ERROR_TOKEN.raw(), GRAMMAR);
    let mut p = Parser::new(&input);
    query(&mut p);
    let parse = build(&input, p.finish());
    (SyntaxNode::new_root(parse.green.clone()), parse)
}

fn query(p: &mut Parser<'_>) {
    let root = p.start();
    while !p.at_eof() {
        match clause_at(p, 0) {
            Some((name, node)) => clause(p, name, node),
            None => p.err_and_bump("expected a clause, such as `where(…)`"),
        }
    }
    root.complete(p, K::QUERY.raw());
}

fn kind(p: &Parser<'_>, n: usize) -> K {
    K::from_raw(p.nth(n))
}

/// Whether the `n`th token is the word `text`, in any case.
fn word(p: &Parser<'_>, n: usize, text: &str) -> bool {
    kind(p, n) == K::WORD && p.nth_text(n).eq_ignore_ascii_case(text)
}

fn bump_as(p: &mut Parser<'_>, kind: K) {
    p.bump_as(kind.raw());
}

fn eat(p: &mut Parser<'_>, k: K) -> bool {
    let there = kind(p, 0) == k;
    if there {
        p.bump();
    }
    there
}

fn expect(p: &mut Parser<'_>, k: K, message: &str) -> bool {
    let there = eat(p, k);
    if !there {
        p.error(message);
    }
    there
}

/// The clause that starts at the `n`th token: its name's kind and its node's.
fn clause_at(p: &Parser<'_>, n: usize) -> Option<(K, K)> {
    if kind(p, n) != K::WORD || kind(p, n + 1) != K::L_PAREN {
        return None;
    }
    CLAUSES
        .iter()
        .find(|(name, _, _)| word(p, n, name))
        .map(|&(_, kw, node)| (kw, node))
}

fn clause(p: &mut Parser<'_>, name: K, node: K) {
    let m = p.start();
    bump_as(p, name);
    expect(p, K::L_PAREN, "expected `(`");
    match node {
        K::FROM_CLAUSE => from(p),
        K::SELECT_CLAUSE => list(p, select_item),
        K::WHERE_CLAUSE => filter(p),
        K::GROUPBY_CLAUSE => list(p, key),
        K::CALCULATE_CLAUSE => function_call(p),
        K::HAVING_CLAUSE => having(p),
        K::SORT_CLAUSE => sort(p),
        K::LIMIT_CLAUSE => list(p, number),
        _ => number(p),
    }
    close(p);
    m.complete(p, node.raw());
}

/// The clause's `)`. What stands before it and no rule took is one error.
fn close(p: &mut Parser<'_>) {
    if eat(p, K::R_PAREN) {
        return;
    }
    p.error("expected `)`");
    let mut open = 0_usize;
    while !p.at_eof() {
        match kind(p, 0) {
            K::R_PAREN if open == 0 => break,
            K::R_PAREN => open -= 1,
            K::L_PAREN => open += 1,
            _ if open == 0 && clause_at(p, 0).is_some() => break,
            _ => {}
        }
        p.err_and_bump("unexpected");
    }
    eat(p, K::R_PAREN);
}

fn list(p: &mut Parser<'_>, item: fn(&mut Parser<'_>)) {
    item(p);
    while eat(p, K::COMMA) {
        item(p);
    }
}

fn from(p: &mut Parser<'_>) {
    if word(p, 0, "event_type") {
        bump_as(p, K::EVENT_TYPE_KW);
    } else {
        p.error("expected `event_type = <type>`");
        return;
    }
    if !expect(p, K::EQ, "expected `=` after `event_type`") {
        return;
    }
    if matches!(kind(p, 0), K::WORD | K::STRING) {
        literal(p);
    } else {
        p.error("expected an event type");
    }
}

fn select_item(p: &mut Parser<'_>) {
    let m = p.start();
    key(p);
    if word(p, 0, "as") {
        let alias = p.start();
        bump_as(p, K::AS_KW);
        key(p);
        alias.complete(p, K::ALIAS.raw());
    }
    m.complete(p, K::SELECT_ITEM.raw());
}

fn key(p: &mut Parser<'_>) {
    if !matches!(kind(p, 0), K::WORD | K::STRING) {
        p.error("expected a key");
        return;
    }
    let m = p.start();
    p.bump();
    m.complete(p, K::KEY.raw());
}

fn literal(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump();
    m.complete(p, K::LITERAL.raw());
}

fn number(p: &mut Parser<'_>) {
    if kind(p, 0) == K::WORD {
        literal(p);
    } else {
        p.error("expected a number");
    }
}

fn filter(p: &mut Parser<'_>) {
    if or_expr(p).is_none() {
        p.error("expected a condition in `where(…)`");
        return;
    }
    loose(p);
}

fn loose(p: &mut Parser<'_>) {
    if kind(p, 0) == K::COMMA && word(p, 1, "loose") {
        p.bump();
        let m = p.start();
        bump_as(p, K::LOOSE_KW);
        m.complete(p, K::LOOSE_MODIFIER.raw());
    }
}

fn or_expr(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    let first = and_expr(p)?;
    if !word(p, 0, "or") {
        return Some(first);
    }
    let m = first.precede(p);
    while word(p, 0, "or") {
        bump_as(p, K::OR_KW);
        if and_expr(p).is_none() {
            p.error("expected a condition after `OR`");
            break;
        }
    }
    Some(m.complete(p, K::OR_EXPR.raw()))
}

/// Whether an operand can start here, so that juxtaposition is an AND.
fn starts_operand(p: &Parser<'_>) -> bool {
    match kind(p, 0) {
        K::L_PAREN | K::STRING | K::UNCLOSED_STRING | K::REGEX_TOKEN | K::UNCLOSED_REGEX => true,
        K::WORD => !word(p, 0, "or") && !word(p, 0, "and"),
        _ => false,
    }
}

fn and_expr(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    let first = not_expr(p)?;
    if !word(p, 0, "and") && !starts_operand(p) {
        return Some(first);
    }
    let m = first.precede(p);
    loop {
        if word(p, 0, "and") {
            bump_as(p, K::AND_KW);
            if not_expr(p).is_none() {
                p.error("expected a condition after `AND`");
                break;
            }
        } else if !starts_operand(p) || not_expr(p).is_none() {
            break;
        }
    }
    Some(m.complete(p, K::AND_EXPR.raw()))
}

fn family_at(p: &Parser<'_>, n: usize) -> Option<K> {
    if kind(p, n) != K::WORD {
        return None;
    }
    let text = p.nth_text(n);
    FAMILIES
        .iter()
        .zip(FAMILY_KINDS)
        .find(|(name, _)| text.eq_ignore_ascii_case(name))
        .map(|(_, k)| k)
}

fn is_symbol(k: K) -> bool {
    matches!(
        k,
        K::EQ
            | K::EQ_EQ
            | K::NEQ
            | K::NEQ_EQ
            | K::LT
            | K::LT_EQ
            | K::GT
            | K::GT_EQ
            | K::NOT_LT
            | K::NOT_LT_EQ
            | K::NOT_GT
            | K::NOT_GT_EQ
    )
}

/// Whether what stands at the `n`th token reads the word before it as a key.
fn after_key(p: &Parser<'_>, n: usize) -> bool {
    match kind(p, n) {
        K::SLASH | K::BANG => true,
        K::COMMA => !(word(p, n + 1, "loose") && kind(p, n + 2) == K::R_PAREN),
        K::WORD => {
            family_at(p, n).is_some()
                || (word(p, n, "not")
                    && (family_at(p, n + 1).is_some() || is_symbol(kind(p, n + 1))))
        }
        k => is_symbol(k),
    }
}

fn not_expr(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    if !word(p, 0, "not") || after_key(p, 1) {
        return primary(p);
    }
    let m = p.start();
    bump_as(p, K::NOT_KW);
    if word(p, 0, "not") && !after_key(p, 1) {
        p.error("two `NOT` in a row: write one, or group");
    } else if primary(p).is_none() {
        p.error("expected a condition after `NOT`");
    }
    Some(m.complete(p, K::NOT_EXPR.raw()))
}

fn primary(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    match kind(p, 0) {
        K::L_PAREN => group(p),
        K::REGEX_TOKEN => Some(keyword(p)),
        K::WORD if word(p, 0, "all") && kind(p, 1) == K::L_PAREN => Some(condition(p)),
        K::WORD | K::STRING => Some(if after_key(p, 1) {
            condition(p)
        } else {
            keyword(p)
        }),
        K::UNCLOSED_STRING | K::UNCLOSED_REGEX => {
            let m = p.start();
            unclosed(p);
            Some(m.complete(p, K::ERROR.raw()))
        }
        _ => None,
    }
}

fn unclosed(p: &mut Parser<'_>) {
    let message = match kind(p, 0) {
        K::UNCLOSED_REGEX => "the regular expression is never closed: missing `/`",
        K::UNCLOSED_VARIABLE => "the variable is never closed: missing `}`",
        _ => "the string is never closed",
    };
    p.err_and_bump(message);
}

fn group(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    if !p.enter() {
        return None;
    }
    let m = p.start();
    p.bump();
    if or_expr(p).is_none() {
        p.error("an empty group: put a condition between the parentheses");
    }
    loose(p);
    expect(p, K::R_PAREN, "missing `)`");
    p.exit();
    Some(m.complete(p, K::GROUP.raw()))
}

fn keyword(p: &mut Parser<'_>) -> CompletedMarker {
    let m = p.start();
    p.bump();
    m.complete(p, K::KEYWORD_SEARCH.raw())
}

fn condition(p: &mut Parser<'_>) -> CompletedMarker {
    let m = p.start();
    let all = word(p, 0, "all") && kind(p, 1) == K::L_PAREN;
    if !all && kind(p, 1) == K::SLASH {
        key(p);
        p.bump();
        return m.complete(p, K::PRESENCE.raw());
    }
    if !all && matches!(kind(p, 1), K::EQ_EQ | K::NEQ_EQ) {
        key(p);
        p.bump();
        key(p);
        loose(p);
        return m.complete(p, K::KEY_COMPARISON.raw());
    }
    let keys = p.start();
    if all {
        bump_as(p, K::ALL_KW);
        p.bump();
    }
    key(p);
    while kind(p, 0) == K::COMMA {
        p.bump();
        key(p);
    }
    if all {
        expect(p, K::R_PAREN, "missing `)` after `ALL(`");
    }
    keys.complete(p, K::KEY_LIST.raw());
    if let Some(op) = operator(p) {
        value(p, op);
        loose(p);
    }
    m.complete(p, K::CONDITION.raw())
}

/// The operator: the kind of its symbol or family, when there is one.
fn operator(p: &mut Parser<'_>) -> Option<K> {
    let m = p.start();
    if word(p, 0, "not") {
        bump_as(p, K::NOT_KW);
    } else {
        eat(p, K::BANG);
    }
    let found = if let Some(family) = family_at(p, 0) {
        bump_as(p, family);
        Some(family)
    } else if is_symbol(kind(p, 0)) {
        let symbol = kind(p, 0);
        p.bump();
        Some(symbol)
    } else {
        p.error("expected an operator");
        None
    };
    m.complete(p, K::OPERATOR.raw());
    found
}

/// Whether the operator takes a list.
pub(crate) fn takes_list(op: K) -> bool {
    matches!(
        op,
        K::IN_KW
            | K::IIN_KW
            | K::CONTAINS_ANY_KW
            | K::ICONTAINS_ANY_KW
            | K::CONTAINS_ALL_KW
            | K::ICONTAINS_ALL_KW
            | K::STARTS_WITH_ANY_KW
            | K::ISTARTS_WITH_ANY_KW
    )
}

/// The value of `op`, which says whether a list may or must stand here.
fn value(p: &mut Parser<'_>, op: K) {
    match kind(p, 0) {
        K::L_BRACK => {
            if !takes_list(op) && !matches!(op, K::EQ | K::NEQ) {
                p.error("this operator takes one value, not a list");
            }
            value_list(p);
        }
        K::VARIABLE_TOKEN => scalar(p),
        _ => {
            if takes_list(op) {
                p.error("this operator takes a list `[…]`");
            }
            scalar(p);
        }
    }
}

fn value_list(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump();
    loop {
        if matches!(kind(p, 0), K::R_BRACK | K::L_BRACK | K::EOF) {
            p.error("expected a value in the list");
            break;
        }
        scalar(p);
        if !eat(p, K::COMMA) {
            break;
        }
    }
    expect(p, K::R_BRACK, "missing `]`");
    m.complete(p, K::LIST.raw());
}

/// A value that is not a list. Never recurses.
fn scalar(p: &mut Parser<'_>) {
    match kind(p, 0) {
        K::WORD if word(p, 0, "ip") && kind(p, 1) == K::L_PAREN => {
            let m = p.start();
            bump_as(p, K::IP_KW);
            p.bump();
            if matches!(kind(p, 0), K::WORD | K::STRING) {
                literal(p);
            } else {
                p.error("expected a CIDR block in `IP(…)`");
            }
            expect(p, K::R_PAREN, "missing `)` after `IP(`");
            m.complete(p, K::IP_CALL.raw());
        }
        K::WORD if word(p, 0, "nocase") && kind(p, 1) == K::L_PAREN => {
            let m = p.start();
            bump_as(p, K::NOCASE_KW);
            p.bump();
            match kind(p, 0) {
                K::WORD | K::STRING => literal(p),
                K::VARIABLE_TOKEN => variable(p),
                _ => p.error("expected a value in `NOCASE(…)`"),
            }
            expect(p, K::R_PAREN, "missing `)` after `NOCASE(`");
            m.complete(p, K::NOCASE_CALL.raw());
        }
        K::WORD | K::STRING => literal(p),
        K::REGEX_TOKEN => {
            let m = p.start();
            p.bump();
            m.complete(p, K::REGEX.raw());
        }
        K::VARIABLE_TOKEN => variable(p),
        K::UNCLOSED_STRING | K::UNCLOSED_REGEX | K::UNCLOSED_VARIABLE => unclosed(p),
        _ => p.error("expected a value"),
    }
}

fn variable(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump();
    m.complete(p, K::VARIABLE.raw());
}

fn function_call(p: &mut Parser<'_>) {
    let m = p.start();
    let name = if kind(p, 0) == K::WORD {
        p.nth_text(0)
    } else {
        ""
    };
    let bare = BARE_FUNCTIONS.iter().any(|f| name.eq_ignore_ascii_case(f));
    let keyed = !bare && KEY_FUNCTIONS.iter().any(|f| name.eq_ignore_ascii_case(f));
    if !bare && !keyed {
        p.error(
            "expected a function: count, sum, average, unique, min, max, percentile, sd or bytes",
        );
        m.complete(p, K::FUNCTION_CALL.raw());
        return;
    }
    let percentile = name.eq_ignore_ascii_case("percentile") || name.eq_ignore_ascii_case("pctl");
    bump_as(p, K::FUNCTION_NAME);
    if percentile {
        expect(p, K::L_PAREN, "expected `(N)` after the percentile");
        number(p);
        expect(p, K::R_PAREN, "expected `)` after the percentile");
    }
    if keyed && expect(p, K::COLON, "expected `:key` after the function") {
        key(p);
    }
    m.complete(p, K::FUNCTION_CALL.raw());
}

fn having(p: &mut Parser<'_>) {
    function_call(p);
    if let Some(op) = operator(p) {
        value(p, op);
    }
}

fn sort(p: &mut Parser<'_>) {
    if word(p, 0, "asc") {
        bump_as(p, K::ASC_KW);
    } else if word(p, 0, "desc") {
        bump_as(p, K::DESC_KW);
    } else {
        p.error("expected `asc` or `desc`");
    }
}
