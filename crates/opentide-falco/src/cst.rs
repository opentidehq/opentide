//! Falco's concrete syntax tree: a parser over [`opentide_parse`] that
//! follows `grammars/tree-sitter-opentide-falco/grammar.js` (libsinsp's
//! condition grammar), and what the editor reads from the tree: the field
//! names. The highlight captures are `highlight.rs`'s, handed out by the one
//! walk of `check.rs`.
//!
//! Diagnostics do not come from here: the tree recovers rather than
//! reports. The checks read it through the typed AST of `falco.ungram`
//! ([`crate::lower`]); where it has an error, [`crate::parser`], the port of
//! libsinsp's parser, gives libsinsp's verdict and message.
//!
//! `or` < `and` < `not`; a run of `and` (or `or`) is one flat node, so a
//! 20,000-term chain is not 20,000 levels deep.

use crate::lexer::lex;
use crate::parser::{MODIFIERS, unescape_str};
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use opentide_parse::{
    Grammar, Input, LastParse, Parse, Parser, TokenSet, build, debug_errors, debug_tree,
};
use rowan::{NodeOrToken, TextSize};
use std::collections::BTreeSet;
use std::rc::Rc;

/// Nesting deeper than this is one error. libsinsp's own limit is 100 and
/// stays an analysis check ([`crate::parser`]); the floor every language keeps
/// is `deep_queries`' `NESTING_CEILING`. A level of parentheses is six frames of
/// this descent (`group`, `expression`, the `or` and `and` `chain`s, `unary`,
/// `check`) and a transformer one (`call`, `transformer_argument`); a level
/// is at most four nodes of the tree (`m or m and not (`: or, and, not, the
/// parentheses), so the tree stays near 2,050 levels, under
/// [`opentide_parse::MAX_TREE_DEPTH`].
pub(crate) const MAX_DEPTH: u32 = 512;

const UNEXPECTED: &str = "unexpected";

/// What ends a bare string: delimiters, `=`, quotes. A transformer's name
/// holds its `(`.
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
const ARGUMENT_STOP: TokenSet = K::set(&[K::LBracket, K::RBracket, K::QuotedString, K::ErrorToken]);
const OPERAND_START: TokenSet =
    K::set(&[K::LParen, K::FieldName, K::TransformerName, K::Identifier]);

/// The string operators (a modifier may follow them).
const COMPARISON_WORDS: [&str; 9] = [
    "contains",
    "icontains",
    "bcontains",
    "startswith",
    "bstartswith",
    "endswith",
    "glob",
    "iglob",
    "regex",
];
const LIST_WORDS: [&str; 3] = ["in", "intersects", "pmatch"];

/// A tree and its parse.
pub(crate) type Parsed = (SyntaxNode, Parse);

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
pub(crate) const GRAMMAR: Grammar = Grammar {
    eof: K::Eof.raw(),
    error: K::Error.raw(),
    trivia: K::set(&[K::Whitespace]),
    max_depth: MAX_DEPTH,
};

/// Parses `source`.
pub(crate) fn parse(source: &str) -> Parsed {
    #[cfg(test)]
    TREE_PARSES.set(TREE_PARSES.get() + 1);
    let input = Input::new(source, lex(source), GRAMMAR);
    let mut p = Parser::new(&input);
    source_file(&mut p);
    let parse = build(&input, p.finish());
    (SyntaxNode::new_root(parse.green.clone()), parse)
}

/// `source`'s tree and its errors as text, for snapshots.
#[must_use]
pub fn debug_parse(source: &str) -> String {
    let (root, parse) = parse(source);
    let mut out = debug_tree(&root, K::name);
    let errors = debug_errors(&parse.errors, |k| K::from_raw(k).name());
    if !errors.is_empty() {
        out.push_str("errors:\n");
        out.push_str(&errors);
    }
    out
}

fn word(p: &Parser<'_>, text: &str) -> bool {
    p.nth(0) == K::Identifier.raw() && p.nth_text(0) == text
}

fn at(p: &Parser<'_>, kind: K) -> bool {
    p.nth(0) == kind.raw()
}

/// A quoted string, when the current token is one. libsinsp unescapes it as
/// it lexes it and refuses an escape it cannot read (`unescape_str`): that
/// string is an error in the tree.
fn quoted(p: &mut Parser<'_>) -> bool {
    if !p.at(K::QuotedString.raw()) {
        return false;
    }
    let text = p.current_text();
    match text
        .contains('\\')
        .then(|| unescape_str(text.as_bytes()))
        .and_then(Result::err)
    {
        Some(message) => p.err_and_bump(message),
        None => p.bump(),
    }
    true
}

/// Whether the current token is `kind` and starts at `end`: libsinsp reads
/// `[` and the operator's second `=` only when nothing comes between.
fn adjacent(p: &Parser<'_>, end: TextSize, kind: K) -> bool {
    at(p, kind) && p.current_range().is_some_and(|r| r.start() == end)
}

/// The end of the current token, which the caller is about to consume.
fn end_of_current(p: &Parser<'_>) -> TextSize {
    p.current_range()
        .map_or_else(|| TextSize::from(0), |r| r.end())
}

fn source_file(p: &mut Parser<'_>) {
    let m = p.start();
    if !p.at_eof() {
        if (word(p, "and") || word(p, "or")) && (blank_follows(p) || paren_touches(p)) {
            // A tuning's condition is a fragment that starts with `and` or `or`
            // and a blank or a `(` (`check.rs`'s `leading_bool_op`); `and`
            // alone is a macro's name, as libsinsp reads it.
            let f = p.start();
            let kw = if word(p, "and") { K::AndKw } else { K::OrKw };
            p.bump_as(kw.raw());
            expression(p);
            f.complete(p, K::AppendFragment.raw());
        } else {
            expression(p);
        }
    }
    // What follows a complete condition cannot continue it: skip a token, and
    // read on.
    while !p.at_eof() {
        p.err_and_bump(UNEXPECTED);
        if p.at_set(OPERAND_START) {
            expression(p);
        }
    }
    m.complete(p, K::SourceFile.raw());
}

fn expression(p: &mut Parser<'_>) {
    chain(p, "or", K::OrKw, K::OrExpression, |p| {
        chain(p, "and", K::AndKw, K::AndExpression, unary);
    });
}

/// `operand (word operand)*` as one node of `node` when a `word` follows.
fn chain(p: &mut Parser<'_>, text: &str, kw: K, node: K, operand: fn(&mut Parser<'_>)) {
    let m = p.start();
    operand(p);
    if !word(p, text) {
        m.abandon(p);
        return;
    }
    while word(p, text) {
        p.bump_as(kw.raw());
        operand(p);
    }
    m.complete(p, node.raw());
}

/// Whether the current token is the keyword `not`: libsinsp reads it with a
/// blank or a `(` right after it, and as a macro's name otherwise (`a and
/// not` is `a and <the macro not>`).
fn not_keyword(p: &Parser<'_>) -> bool {
    word(p, "not") && (blank_follows(p) || paren_touches(p))
}

/// Whether a `(` touches the end of the current token.
fn paren_touches(p: &Parser<'_>) -> bool {
    p.nth(1) == K::LParen.raw()
        && p.current_range()
            .zip(p.nth_range(1))
            .is_some_and(|(this, next)| next.start() == this.end())
}

/// `not` (any number) then a check, as one node.
fn unary(p: &mut Parser<'_>) {
    if !not_keyword(p) {
        check(p);
        return;
    }
    let m = p.start();
    while not_keyword(p) {
        p.bump_as(K::NotKw.raw());
    }
    check(p);
    m.complete(p, K::NotExpression.raw());
}

fn check(p: &mut Parser<'_>) {
    match p.nth(0) {
        k if k == K::LParen.raw() => group(p),
        k if k == K::FieldName.raw() || k == K::TransformerName.raw() => comparison(p),
        // A name alone is a macro (`and` and `or` too, where no operator can
        // follow a check).
        k if k == K::Identifier.raw() => {
            let m = p.start();
            p.bump();
            m.complete(p, K::MacroReference.raw());
        }
        _ => p.err_recover("expected a condition", K::set(&[K::RParen])),
    }
}

fn group(p: &mut Parser<'_>) {
    if !p.enter() {
        return;
    }
    let m = p.start();
    p.bump();
    expression(p);
    close(p, "missing `)`");
    m.complete(p, K::ParenthesizedExpression.raw());
    p.exit();
}

/// `)`; anything else before it is one error node.
fn close(p: &mut Parser<'_>, missing: &str) {
    if p.eat(K::RParen.raw()) {
        return;
    }
    if !p.at_eof() {
        p.err_until(UNEXPECTED, K::set(&[K::RParen]));
        if p.eat(K::RParen.raw()) {
            return;
        }
    }
    p.error(missing);
}

fn comparison(p: &mut Parser<'_>) {
    let m = p.start();
    operand(p);
    match operator(p) {
        Operator::Unary => {}
        Operator::Compare(end) => value(p, end),
        Operator::Number => number_value(p),
        Operator::List => list_value(p, true),
        Operator::Missing => p.error("expected an operator"),
    }
    m.complete(p, K::Comparison.raw());
}

fn operand(p: &mut Parser<'_>) {
    if at(p, K::FieldName) {
        field(p);
    } else if is_val(p) {
        p.err_and_bump(VAL_ONLY_RIGHT);
    } else {
        call(p);
    }
}

const VAL_ONLY_RIGHT: &str = "`val(` takes a field on the right of an operator only";

/// `val(`, which libsinsp reads on the right of an operator only.
fn is_val(p: &Parser<'_>) -> bool {
    at(p, K::TransformerName) && p.nth_text(0) == "val("
}

/// `name`, with its `[argument]` when the `[` follows at once.
fn field(p: &mut Parser<'_>) {
    let m = p.start();
    let end = end_of_current(p);
    p.bump();
    if adjacent(p, end, K::LBracket) {
        field_argument(p);
    }
    m.complete(p, K::Field.raw());
}

/// `[` and an argument, a quoted string or a bare string, and `]`, with no
/// blank between them: libsinsp's `parse_optional_field_arg` lexes each
/// where the last ended.
fn field_argument(p: &mut Parser<'_>) {
    let m = p.start();
    let mut end = end_of_current(p);
    p.bump();
    if touches(p, end) && at(p, K::QuotedString) {
        end = end_of_current(p);
        quoted(p);
    } else {
        let value = p.start();
        match touches(p, end).then(|| glue_to(p, ARGUMENT_STOP)).flatten() {
            Some(after) => {
                end = after;
                value.complete(p, K::ArgumentValue.raw());
            }
            None => {
                value.abandon(p);
                p.error("expected a field argument");
            }
        }
    }
    if touches(p, end) {
        p.expect(K::RBracket.raw(), "missing `]`");
    } else {
        p.error("missing `]`");
    }
    m.complete(p, K::FieldArgument.raw());
}

/// Whether the current token starts at `end`.
fn touches(p: &Parser<'_>, end: TextSize) -> bool {
    p.current_range().is_some_and(|r| r.start() == end)
}

/// A run of tokens that touch, none of them in `stop`: what libsinsp reads as
/// one bare string. `false` when there is none.
fn glue(p: &mut Parser<'_>, stop: TokenSet) -> bool {
    glue_to(p, stop).is_some()
}

/// [`glue`], and where the string ends.
fn glue_to(p: &mut Parser<'_>, stop: TokenSet) -> Option<TextSize> {
    let mut end = match p.current_range() {
        Some(r) if !stop.contains(p.nth(0)) => r.start(),
        _ => return None,
    };
    while let Some(r) = p.current_range() {
        if r.start() != end || stop.contains(p.nth(0)) {
            break;
        }
        end = r.end();
        p.bump();
    }
    Some(end)
}

enum Operator {
    Unary,
    /// A string operator, which ends at the offset.
    Compare(TextSize),
    /// `<`, `<=`, `>` or `>=`.
    Number,
    List,
    Missing,
}

/// The operator after a field: `exists`, `=`, `==`, `!=`, `<`, `<=`, `>`,
/// `>=`, a string operator, or a list operator.
fn operator(p: &mut Parser<'_>) -> Operator {
    let kind = p.nth(0);
    if kind == K::Identifier.raw() {
        let (node, op) = match p.nth_text(0) {
            "exists" => (K::UnaryOperator, Operator::Unary),
            // libsinsp's `lex_operator_list` reads a word operator only with a
            // blank after it.
            w if COMPARISON_WORDS.contains(&w) => {
                if !blank_follows(p) {
                    return Operator::Missing;
                }
                (K::ComparisonOperator, Operator::Compare(end_of_current(p)))
            }
            w if LIST_WORDS.contains(&w) => (K::ListOperator, Operator::List),
            _ => return Operator::Missing,
        };
        let m = p.start();
        p.bump();
        m.complete(p, node.raw());
        return op;
    }
    // A symbol, with an `=` that touches it: `==`, `!=`, `<=`, `>=`.
    let text = p.nth_text(0);
    if kind != K::Eq.raw() && !(kind == K::Other.raw() && matches!(text, "<" | ">" | "!")) {
        return Operator::Missing;
    }
    let bang = text == "!";
    let number = matches!(text, "<" | ">");
    let m = p.start();
    let mut end = end_of_current(p);
    p.bump();
    let touching = adjacent(p, end, K::Eq);
    if touching {
        end = end_of_current(p);
        p.bump();
    }
    if bang && !touching {
        // A lone `!` is no operator.
        m.complete(p, K::Error.raw());
        p.error("expected `!=`");
        return Operator::Missing;
    }
    m.complete(p, K::ComparisonOperator.raw());
    if number {
        Operator::Number
    } else {
        Operator::Compare(end)
    }
}

/// A number operator's right side: one number or a transformer, which is all
/// libsinsp's `parse_num_value_or_transformer` lexes. What touches a number
/// is a stray token.
fn number_value(p: &mut Parser<'_>) {
    if at(p, K::TransformerName) {
        call(p);
    } else if at(p, K::Number) {
        let m = p.start();
        p.bump();
        m.complete(p, K::BareString.raw());
    } else {
        p.error("expected a number value or a field with a valid transformer");
    }
}

/// Whether a blank (libsinsp's `lex_blank`) follows the current token.
fn blank_follows(p: &Parser<'_>) -> bool {
    p.current_range().is_some_and(|r| {
        p.source()
            .as_bytes()
            .get(usize::from(r.end()))
            .is_some_and(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n'))
    })
}

/// A string operator's right side, the operator ending at `op_end`: a value,
/// or a modifier and a list.
fn value(p: &mut Parser<'_>, op_end: TextSize) {
    if at(p, K::TransformerName) {
        call(p);
    } else if !quoted(p) {
        let m = p.start();
        if modifier_follows(p, op_end) {
            p.bump();
            m.complete(p, K::OperatorModifier.raw());
            list_value(p, false);
        } else if glue(p, VALUE_STOP) {
            m.complete(p, K::BareString.raw());
        } else {
            m.abandon(p);
            p.error("expected a value");
        }
    }
}

/// libsinsp's `lex_str_op_modifier`, `list_value_follows` and
/// `bool_keyword_follows`: the current token is a modifier when a blank
/// comes before and after it and a list or a list's name follows that is not
/// a boolean keyword. Anything else is a value, and a word after it ends the
/// condition (libsinsp: `unexpected token`).
fn modifier_follows(p: &Parser<'_>, op_end: TextSize) -> bool {
    let (Some(at_word), Some(next)) = (p.current_range(), p.nth_range(1)) else {
        return false;
    };
    word_in(p, MODIFIERS)
        && at_word.start() > op_end
        && next.start() > at_word.end()
        && (p.nth(1) == K::LParen.raw()
            || (p.nth_text(1).starts_with(|c: char| c.is_ascii_alphabetic())
                && !bool_keyword(p.nth_text(1))))
}

fn word_in(p: &Parser<'_>, words: &[&str]) -> bool {
    p.nth(0) == K::Identifier.raw() && words.contains(&p.nth_text(0))
}

/// Whether `text` starts with `and`, `or` or `not` and no letter, digit or
/// underscore-free boundary follows (`bool_keyword_follows`: `not_a` counts).
fn bool_keyword(text: &str) -> bool {
    ["and", "or", "not"].iter().any(|kw| {
        text.strip_prefix(kw)
            .is_some_and(|rest| !rest.starts_with(|c: char| c.is_ascii_alphanumeric()))
    })
}

/// A list: `(a, b)`, or a list's name; after a list operator also a transformer.
fn list_value(p: &mut Parser<'_>, transformers: bool) {
    let kind = p.nth(0);
    if kind == K::LParen.raw() {
        value_list(p);
    } else if kind == K::Identifier.raw() {
        let m = p.start();
        p.bump();
        m.complete(p, K::ListReference.raw());
    } else if transformers && kind == K::TransformerName.raw() {
        call(p);
    } else {
        p.error("expected a list");
    }
}

fn value_list(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump();
    if refused_first_item_closes(p) {
        // libsinsp's `try_parse_list_expr` catches the failure of the first
        // item, and `lex_quoted_str` has moved past the string before
        // `unescape_str` threw: the `)` that touches it closes an empty list.
        p.bump();
    } else if !at(p, K::RParen) {
        loop {
            list_item(p);
            if !p.eat(K::Comma.raw()) {
                break;
            }
        }
    }
    p.expect(K::RParen.raw(), "missing `)`");
    m.complete(p, K::ValueList.raw());
}

/// Whether the current token, a list's first item, is a quoted string whose
/// escapes libsinsp refuses, and a `)` touches it: no blank, as libsinsp lexes
/// none between its catch and the `)`.
fn refused_first_item_closes(p: &Parser<'_>) -> bool {
    at(p, K::QuotedString)
        && p.nth(1) == K::RParen.raw()
        && p.current_range()
            .zip(p.nth_range(1))
            .is_some_and(|(this, next)| next.start() == this.end())
        && unescape_str(p.current_text().as_bytes()).is_err()
}

fn list_item(p: &mut Parser<'_>) {
    if quoted(p) {
        return;
    }
    let m = p.start();
    if glue(p, VALUE_STOP) {
        m.complete(p, K::BareString.raw());
    } else {
        m.abandon(p);
        p.err_recover("expected a value", K::set(&[K::Comma, K::RParen]));
    }
}

/// A transformer: `name(` arguments `)`, with an optional `[argument]`.
/// `val(` takes one field and makes a value transformer.
fn call(p: &mut Parser<'_>) {
    if !at(p, K::TransformerName) {
        p.err_recover("expected a transformer", K::set(&[K::Comma, K::RParen]));
        return;
    }
    if !p.enter() {
        return;
    }
    let value = p.nth_text(0) == "val(";
    let m = p.start();
    p.bump();
    if value {
        if at(p, K::FieldName) {
            field(p);
        } else {
            p.error("expected a field");
        }
    } else {
        loop {
            transformer_argument(p);
            if !p.eat(K::Comma.raw()) {
                break;
            }
        }
    }
    let end = end_of_current(p);
    if p.expect(K::RParen.raw(), "missing `)`") && adjacent(p, end, K::LBracket) {
        field_argument(p);
    }
    m.complete(
        p,
        if value {
            K::ValueTransformer
        } else {
            K::FieldTransformer
        }
        .raw(),
    );
    p.exit();
}

fn transformer_argument(p: &mut Parser<'_>) {
    match p.nth(0) {
        k if k == K::FieldName.raw() => field(p),
        _ if is_val(p) => p.err_and_bump(VAL_ONLY_RIGHT),
        k if k == K::TransformerName.raw() => call(p),
        k if k == K::LParen.raw() => transformer_list(p),
        k if k == K::Number.raw() => p.bump(),
        k if k == K::QuotedString.raw() => drop(quoted(p)),
        _ => p.err_recover(
            "expected a transformer argument",
            K::set(&[K::Comma, K::RParen]),
        ),
    }
}

fn transformer_list(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump();
    if !at(p, K::RParen) {
        loop {
            match p.nth(0) {
                k if k == K::FieldName.raw() => field(p),
                _ if is_val(p) => p.err_and_bump(VAL_ONLY_RIGHT),
                k if k == K::TransformerName.raw() => call(p),
                k if k == K::Number.raw() => p.bump(),
                k if k == K::QuotedString.raw() => drop(quoted(p)),
                _ => p.err_recover("expected a list item", K::set(&[K::Comma, K::RParen])),
            }
            if !p.eat(K::Comma.raw()) {
                break;
            }
        }
    }
    p.expect(K::RParen.raw(), "missing `)`");
    m.complete(p, K::TransformerList.raw());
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

#[cfg(test)]
mod tests {
    use super::{K, NodeOrToken, SyntaxNode, TextSize, is_number};
    use crate::assist::token_at;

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
