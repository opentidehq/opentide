//! The statements: `let`, `declare query_parameters`, a function definition, a
//! type, a control command.

use super::reserved::{self, Place};
use super::{P, expr, tabular};
#[cfg(verus_keep_ghost)]
use super::{bad, reads, ready, within};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::syntax::SyntaxKind as K;
use opentide_parse::TokenSet;
#[cfg(verus_keep_ghost)]
use opentide_parse::group_follows;
use vstd::prelude::*;

/// What ends the tokens of an error after the query: only the end of the text.
#[verus_spec(ensures true)]
const NOTHING: TokenSet = K::set(&[]);

/// `SourceFile = (LetStatement | QueryParametersStatement | Query ';'?)* ControlCommand?`:
/// Kusto takes several queries, each ended by a `;` when a statement follows
/// it (`T; U`, `T | take 1; let x = 1; x`), and one `;` after the last.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.pos == 0,
        !old(p)@.failed(),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.cut() || final(p)@.failed() == !g::accepts(old(p)@.toks),
)]
pub(super) fn source_file(p: &mut P<'_>) {
    let m = p.start();
    let mut queries = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            ready(*p),
            p@.follows(old(p)@),
            p@.cut() || if p@.failed() {
                !g::accepts(old(p)@.toks)
            } else {
                g::accepts(old(p)@.toks) == g::statements(p@.toks, p@.pos, queries)
            },
        ensures
            ready(*p),
            p@.follows(old(p)@),
            p@.cut() || if p@.failed() {
                !g::accepts(old(p)@.toks)
            } else {
                g::accepts(old(p)@.toks) == (p@.pos == p@.toks.len())
            },
        decreases p@.left(),
    ))]
    loop {
        // `let | take 1` reads a table named `let`.
        if matches!(p.current(), K::LET_KW) && !matches!(p.nth(1), K::PIPE) {
            let_statement(p);
        } else if at_query_parameters(p) {
            query_parameters(p);
        } else if matches!(p.current(), K::DOT) && !queries {
            control_command(p);
            break;
        } else if p.at_eof() {
            break;
        } else {
            let q = p.start();
            tabular::tabular_expression(p);
            p.done(q, K::QUERY);
            queries = true;
            // Not `eat`, so that the `;` is not offered in the error after
            // a query.
            if !matches!(p.current(), K::SEMICOLON) {
                break;
            }
            p.bump();
        }
    }
    if !p.at_eof() {
        p.err_until("unexpected input after the query", NOTHING);
    }
    p.done(m, K::SOURCE_FILE);
}

/// Whether `declare query_parameters(` starts here.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::declares_parameters(p@.toks, p@.pos),
)]
fn at_query_parameters(p: &P<'_>) -> bool {
    matches!(p.current(), K::DECLARE_KW)
        && matches!(p.nth(1), K::IDENT)
        && reserved::same(p.nth_text(1), "query_parameters")
        && matches!(p.nth(2), K::L_PAREN)
}

/// `declare query_parameters(name: type = default, ...);`
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::declares_parameters(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::query_parameters(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
)]
fn query_parameters(p: &mut P<'_>) {
    let m = p.start();
    p.bump();
    p.bump();
    p.bump();
    // One parameter at least: Kusto rejects `query_parameters()`.
    parameters(p);
    p.expect(K::R_PAREN);
    statement_end(p);
    p.done(m, K::QUERY_PARAMETERS_STATEMENT);
}

/// `name: type, name: type = default`: at least one parameter.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::parameters(old(p)@.toks, old(p)@.pos)),
)]
fn parameters(p: &mut P<'_>) {
    proof_decl! { let ghost whole = g::parameters(old(p)@.toks, old(p)@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, whole, g::parameters(p@.toks, p@.pos)),
        ensures
            ready(*p),
            reads(p@, old(p)@, whole),
        decreases p@.left(),
    ))]
    loop {
        parameter(p);
        if !p.eat(K::COMMA) {
            break;
        }
    }
}

/// `let name = value;`
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::LET_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::let_statement(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 0nat,
)]
fn let_statement(p: &mut P<'_>) {
    proof! { reveal(g::let_statement); reveal(g::let_value); }
    let m = p.start();
    p.bump();
    p.expect_name_at(Place::Listed);
    p.expect(K::EQ);
    if matches!(p.current(), K::MATERIALIZE_KW) && matches!(p.nth(1), K::L_PAREN) {
        tabular::materialized(p);
    } else {
        let_value(p);
    }
    statement_end(p);
    p.done(m, K::LET_STATEMENT);
}

/// The `;` after a statement, which the last one of the text may leave out:
/// `let x = 1` alone is a query to Kusto.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        within(final(p)@, old(p)@, g::statement_end(old(p)@.toks, Some(old(p)@.pos)), Some(final(p)@.pos)),
)]
fn statement_end(p: &mut P<'_>) {
    if !p.at_eof() {
        p.expect(K::SEMICOLON);
    }
}

/// What a `let` binds: a function, a table or a scalar.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::let_value(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 2nat,
)]
fn let_value(p: &mut P<'_>) {
    proof! { reveal(g::let_value); reveal(g::function); }
    // A function body holds `let`s whose values are functions again: the
    // nesting guard bounds that recursion as it bounds expressions.
    if !p.enter() {
        return;
    }
    if at_function_definition(p) {
        function_definition(p);
    } else {
        bound(p);
    }
    p.exit();
}

/// What a function's body ends in: a table or a scalar. A function there is an
/// error, and still read, so that nothing after it is noise.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::body_value(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 2nat,
)]
fn body_value(p: &mut P<'_>) {
    proof! { reveal(g::function); }
    if !p.enter() {
        return;
    }
    if at_body_opener(p) {
        p.error(FUNCTION_AS_VALUE);
        // Looked at again: an error may stop the parse, and the function is
        // then not read.
        if at_body_opener(p) {
            function_definition(p);
        }
        // Operators after it are read too, as after `materialize(...)`.
        if matches!(p.current(), K::PIPE) {
            tabular::stages(p);
        }
    } else {
        bound(p);
    }
    p.exit();
}

/// A table or a scalar. A lone name or call (`let x = T;`, `let x = f(1);`) is
/// tabular, as it was in the tree-sitter grammar; `T + 1` is a scalar.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::bound(old(p)@.toks, old(p)@.pos)),
)]
fn bound(p: &mut P<'_>) {
    proof! { reveal(g::bound); }
    if names_dynamic(p) {
        // `let t = dynamic;`, `let t = (dynamic | take 1);`: a `let` value is
        // no table named `dynamic` or `toscalar`, as in the old grammar (full
        // differential, seed 3); read as the expression it starts, an error.
        expr::expr(p);
    } else if is_tabular(p) {
        tabular::tabular_expression(p);
    } else if let Some(value) = expr::expr_value(p) {
        // A scalar expression a `|` follows (`let x = a and b | project c;`)
        // is a query to Kusto, an error only to its binder: a scalar source.
        if matches!(p.current(), K::PIPE) {
            tabular::pipe_scalar(p, value);
        }
    }
}

/// Whether a function definition starts here, where a `let` binds one:
/// `(...) {`, or `view(...) {`. `view()` is one whatever follows it, as Kusto
/// reads it.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::function_starts(p@.toks, p@.pos),
)]
fn at_function_definition(p: &P<'_>) -> bool {
    at_body_opener(p)
        || at_view(p) && matches!(p.nth(1), K::L_PAREN) && matches!(p.nth(2), K::R_PAREN)
}

/// Whether parameters and the `{` of a function's body start here: `() {`,
/// `(a: int) {`, `view() {`.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::opens_body(p@.toks, p@.pos),
)]
fn at_body_opener(p: &P<'_>) -> bool {
    if at_view(p) {
        matches!(p.nth(1), K::L_PAREN) && matches!(p.nth(p.after_group(1)), K::L_BRACE)
    } else {
        matches!(p.current(), K::L_PAREN) && matches!(p.nth(p.after_group(0)), K::L_BRACE)
    }
}

/// Whether the word `view` is here.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live() && p@.pos < p@.toks.len(),
        p@.cut() || r == g::view(p@.toks, p@.pos),
)]
fn at_view(p: &P<'_>) -> bool {
    matches!(p.current(), K::IDENT) && reserved::same(p.nth_text(0), "view")
}

/// Whether the value starts, past its opening parentheses, with `dynamic` or
/// `toscalar` that open no literal or call.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == g::names_dynamic(p@.toks, p@.pos),
)]
fn names_dynamic(p: &P<'_>) -> bool {
    proof! { p.0.lemma_length(); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.pos + n <= p@.toks.len() <= usize::MAX,
            p@.cut() || g::past_parens(p@.toks, p@.pos + n) == g::past_parens(p@.toks, p@.pos),
        ensures
            p@.cut() || !g::on(p@.toks, p@.pos + n, K::L_PAREN),
        decreases p@.toks.len() - p@.pos - n,
    ))]
    loop {
        if !matches!(p.nth(n), K::L_PAREN) {
            break;
        }
        n += 1;
    }
    matches!(p.nth(n), K::DYNAMIC_KW | K::TOSCALAR_KW) && !matches!(p.nth(n + 1), K::L_PAREN)
}

/// Whether the value that starts here is a tabular expression.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == g::table_starts(p@.toks, p@.pos),
)]
fn is_tabular(p: &P<'_>) -> bool {
    match p.current() {
        // `(a) / 2` is a value, though `(a)` alone is a table.
        K::L_PAREN => p.paren_is_tabular(0) && !p.value_goes_on(p.after_group(0)),
        K::PRINT_KW
        | K::UNION_KW
        | K::DATATABLE_KW
        | K::EXTERNALDATA_KW
        | K::EXTERNAL_DATA_KW
        | K::MATERIALIZE_KW
        | K::SEARCH_KW
        | K::FIND_KW => true,
        K::RANGE_KW if p.any_name_at(1) && matches!(p.nth(1 + p.name_width(1)), K::FROM_KW) => true,
        K::BOOLEAN | K::NULL_KW => false,
        _ => {
            if matches!(p.current(), K::DYNAMIC_KW | K::TOSCALAR_KW)
                && matches!(p.nth(1), K::L_PAREN)
                || !p.any_name_at(0)
            {
                return false;
            }
            let named = p.name_width(0);
            if !matches!(p.nth(named), K::L_PAREN) {
                return value_ends(p, named);
            }
            // `database("d").T` is a table, `f(1).b` a member of a value.
            match tabular::after_qualified_table(p) {
                Some(end) => value_ends(p, end),
                None => value_ends(p, p.after_group(named)),
            }
        }
    }
}

/// Whether nothing of a value is left at the token `n` ahead.
#[verus_spec(r =>
    requires
        ready(*p),
        p@.pos + n <= p@.toks.len(),
    ensures
        p@.cut() || r == g::value_ends(p@.toks, p@.pos + n),
)]
pub(super) fn value_ends(p: &P<'_>, n: usize) -> bool {
    matches!(
        p.nth(n),
        K::SEMICOLON | K::PIPE | K::R_BRACE | K::R_PAREN | K::EOF
    )
}

/// The message for a function where a body's value stands (#5431).
#[verus_verify]
const FUNCTION_AS_VALUE: &str = "a function's body must end in a table or a value, not a function: name the function first, as in `let g = () { T };`, then call it, as in `g()`";

/// `(a: int, t: (*)) { let y = 1; body }`
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::function_starts(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::function(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 1nat,
)]
fn function_definition(p: &mut P<'_>) {
    proof! { reveal(g::function); reveal(g::body); }
    let m = p.start();
    if matches!(p.current(), K::IDENT) {
        p.bump();
    }
    p.bump();
    if !matches!(p.current(), K::R_PAREN) {
        parameters(p);
    }
    p.expect(K::R_PAREN);
    p.expect(K::L_BRACE);
    body(p);
    p.done(m, K::FUNCTION_DEFINITION);
}

/// `let y = 1; value }`, a function's body up to its `}`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::body(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 3nat,
)]
fn body(p: &mut P<'_>) {
    proof_decl! { let ghost whole = g::body(old(p)@.toks, old(p)@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, whole, g::body(p@.toks, p@.pos)),
            p@.left() <= old(p)@.left(),
        ensures
            ready(*p),
            within(p@, old(p)@, whole, g::then(p@.toks, Some(p@.pos), K::R_BRACE)),
        decreases p@.left(),
    ))]
    loop {
        proof! { reveal(g::body); reveal(g::let_statement); }
        if matches!(p.current(), K::LET_KW) {
            let_statement(p);
        } else {
            let function = at_body_opener(p);
            body_value(p);
            let ended = p.eat(K::SEMICOLON);
            // `() { () { 1 }; T }`: the function stands where a statement
            // would, and the value is still to come. One error, not two.
            if !(function && ended) || matches!(p.current(), K::R_BRACE) {
                break;
            }
        }
    }
    p.expect(K::R_BRACE);
}

/// `name: type = default`, the default a literal.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::parameter(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 26nat,
)]
pub(super) fn parameter(p: &mut P<'_>) {
    let m = p.start();
    p.expect_name_at(Place::Declared);
    p.expect(K::COLON);
    type_(p);
    if p.eat(K::EQ) {
        expr::literal(p, "the default of a parameter");
    }
    p.done(m, K::PARAMETER);
}

/// A scalar type, or `(*)` or `(col: type, ...)` for a table.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::type_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 0nat,
)]
pub(super) fn type_(p: &mut P<'_>) {
    let m = p.start();
    if matches!(p.current(), K::L_PAREN) {
        let table = p.start();
        p.bump();
        if !p.eat(K::STAR) {
            columns(p);
        }
        p.expect(K::R_PAREN);
        p.done(table, K::TABLE_TYPE);
    } else {
        scalar(p);
    }
    p.done(m, K::TYPE);
}

/// A scalar type, `dynamic` one of them.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::scalar(old(p)@.toks, old(p)@.pos)),
)]
pub(super) fn scalar(p: &mut P<'_>) {
    if matches!(p.current(), K::DYNAMIC_KW) {
        p.bump();
    } else {
        scalar_type_name(p, false);
    }
}

/// `col: type, ...`: at least one column.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::columns(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 2nat,
)]
fn columns(p: &mut P<'_>) {
    proof_decl! { let ghost whole = g::columns(old(p)@.toks, old(p)@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, whole, g::columns(p@.toks, p@.pos)),
        ensures
            ready(*p),
            reads(p@, old(p)@, whole),
        decreases p@.left(),
    ))]
    loop {
        proof_decl! { let ghost turn = p@; }
        let column = p.start();
        p.expect_name_at(Place::Declared);
        p.expect(K::COLON);

        if p.enter() {
            type_(p);
            p.exit();
        }
        p.done(column, K::TABLE_COLUMN);
        proof! { assert(reads(p@, turn, g::column(turn.toks, turn.pos))); }
        if !p.eat(K::COMMA) {
            break;
        }
    }
}

/// The message for a `name` that is no type.
#[verus_verify(external_body)]
fn no_type(name: &str) -> String {
    format!("`{name}` is not a type")
}

/// A scalar type's name, or "expected a name": `datatable(a: foo)` is an
/// error, as Kusto knows no type `foo`; `find` takes a few more
/// ([`reserved::is_type`]). The name is read either way.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, if g::name(old(p)@.toks, old(p)@.pos) && g::scalar_type(g::text(old(p)@.toks, old(p)@.pos), find) {
            Some(old(p)@.pos + 1)
        } else {
            None
        }),
)]
pub(super) fn scalar_type_name(p: &mut P<'_>, find: bool) {
    if p.name_at(0) && !reserved::is_type(p.nth_text(0), find) {
        let message = no_type(p.nth_text(0));
        p.error(&message);
    }
    p.expect_name();
}

/// The type in `mv-expand x to typeof(t)`: any name, as Kusto parses it.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::typeof_name(old(p)@.toks, old(p)@.pos)),
)]
pub(super) fn typeof_type(p: &mut P<'_>) {
    let m = p.start();
    if !p.eat(K::DYNAMIC_KW) {
        p.expect_name();
    }
    p.done(m, K::TYPE);
}

/// `.show tables`: parsed so that the engine can report it.
#[verus_spec(
    requires
        ready(*old(p)),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::DOT),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, if g::name(old(p)@.toks, old(p)@.pos + 1) {
            Some(g::names(old(p)@.toks, old(p)@.pos + 1))
        } else {
            None
        }),
)]
fn control_command(p: &mut P<'_>) {
    let m = p.start();
    p.bump();
    p.expect_name();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.follows(old(p)@),
            p@.level(old(p)@),
            bad(old(p)@) || p@.cut() || if p@.failed() {
                !g::name(old(p)@.toks, old(p)@.pos + 1)
            } else {
                old(p)@.pos < p@.pos && g::name(old(p)@.toks, old(p)@.pos + 1)
                    && g::names(p@.toks, p@.pos) == g::names(old(p)@.toks, old(p)@.pos + 1)
            },
        ensures
            p@.cut() || !g::name(p@.toks, p@.pos),
        decreases p@.left(),
    ))]
    loop {
        if !p.name_at(0) {
            break;
        }
        p.bump_as(K::IDENT);
    }
    p.done(m, K::CONTROL_COMMAND);
}

verus! {

broadcast use group_follows;

} // verus!
