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

/// `SourceFile = (LetStatement | QueryParametersStatement | Query ';'?)* ControlCommand?`:
/// Kusto takes several queries, each ended by a `;` when a statement follows
/// it (`T; U`, `T | take 1; let x = 1; x`), and one `;` after the last.
pub(super) fn source_file(p: &mut P<'_>) {
    let m = p.start();
    let mut queries = false;
    loop {
        // `let | take 1` reads a table named `let`.
        if p.current() == K::LET_KW && p.nth(1) != K::PIPE {
            let_statement(p);
        } else if at_query_parameters(p) {
            query_parameters(p);
        } else if p.current() == K::DOT && !queries {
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
            if p.current() != K::SEMICOLON {
                break;
            }
            p.bump();
        }
    }
    if !p.at_eof() {
        p.err_until("unexpected input after the query", TokenSet::EMPTY);
    }
    p.done(m, K::SOURCE_FILE);
}

/// Whether `declare query_parameters(` starts here.
fn at_query_parameters(p: &P<'_>) -> bool {
    p.current() == K::DECLARE_KW
        && p.nth(1) == K::IDENT
        && p.nth_text(1) == "query_parameters"
        && p.nth(2) == K::L_PAREN
}

/// `declare query_parameters(name: type = default, ...);`
fn query_parameters(p: &mut P<'_>) {
    let m = p.start();
    p.bump();
    p.bump();
    p.bump();
    // One parameter at least: Kusto rejects `query_parameters()`.
    loop {
        parameter(p);
        if !p.eat(K::COMMA) {
            break;
        }
    }
    p.expect(K::R_PAREN);
    statement_end(p);
    p.done(m, K::QUERY_PARAMETERS_STATEMENT);
}

/// `let name = value;`
fn let_statement(p: &mut P<'_>) {
    let m = p.start();
    p.bump();
    p.expect_name_at(Place::Listed);
    p.expect(K::EQ);
    if p.current() == K::MATERIALIZE_KW && p.nth(1) == K::L_PAREN {
        tabular::materialized(p);
    } else {
        let_value(p);
    }
    statement_end(p);
    p.done(m, K::LET_STATEMENT);
}

/// The `;` after a statement, which the last one of the text may leave out:
/// `let x = 1` alone is a query to Kusto.
fn statement_end(p: &mut P<'_>) {
    if !p.at_eof() {
        p.expect(K::SEMICOLON);
    }
}

/// What a `let` binds: a function, a tabular expression or a scalar. A lone
/// name or call (`let x = T;`, `let x = f(1);`) is tabular, as it was in the
/// tree-sitter grammar; `T + 1` is a scalar.
pub(super) fn let_value(p: &mut P<'_>) {
    // A function body holds `let`s whose values are functions again: the
    // nesting guard bounds that recursion as it bounds expressions.
    if !p.enter() {
        return;
    }
    if at_function_definition(p) {
        function_definition(p);
    } else if names_dynamic(p) {
        // `let t = dynamic;`, `let t = (dynamic | take 1);`: a `let` value is
        // no table named `dynamic` or `toscalar`, as in the old grammar (full
        // differential, seed 3); read as the expression it starts, an error.
        expr::expr(p);
    } else if is_tabular(p) {
        tabular::tabular_expression(p);
    } else if let Some(value) = expr::expr_value(p)
        && p.current() == K::PIPE
    {
        // A scalar expression a `|` follows (`let x = a and b | project c;`)
        // is a query to Kusto, an error only to its binder: a scalar source.
        tabular::pipe_scalar(p, value);
    }
    p.exit();
}

/// Whether a function definition starts here: `(...) {`, or `view(...) {`.
/// `view()` is one whatever follows it, as Kusto reads it.
fn at_function_definition(p: &P<'_>) -> bool {
    let open = usize::from(p.current() == K::IDENT && p.nth_text(0) == "view");
    p.nth(open) == K::L_PAREN
        && ((open == 1 && p.nth(2) == K::R_PAREN) || p.nth(p.after_group(open)) == K::L_BRACE)
}

/// Whether the value starts, past its opening parentheses, with `dynamic` or
/// `toscalar` that open no literal or call.
fn names_dynamic(p: &P<'_>) -> bool {
    let mut n = 0;
    while p.nth(n) == K::L_PAREN {
        n += 1;
    }
    matches!(p.nth(n), K::DYNAMIC_KW | K::TOSCALAR_KW) && p.nth(n + 1) != K::L_PAREN
}

/// Whether the value that starts here is a tabular expression.
fn is_tabular(p: &P<'_>) -> bool {
    let after_value = |n: usize| {
        matches!(
            p.nth(n),
            K::SEMICOLON | K::PIPE | K::R_BRACE | K::R_PAREN | K::EOF
        )
    };
    match p.nth(0) {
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
        K::RANGE_KW if p.any_name_at(1) && p.nth(2) == K::FROM_KW => true,
        K::DYNAMIC_KW | K::TOSCALAR_KW if p.nth(1) == K::L_PAREN => false,
        K::BOOLEAN | K::NULL_KW => false,
        _ if p.any_name_at(0) => {
            let end = if p.nth(1) == K::L_PAREN {
                // `database("d").T` is a table, `f(1).b` a member of a value.
                tabular::after_qualified_table(p).unwrap_or_else(|| p.after_group(1))
            } else {
                1
            };
            after_value(end)
        }
        _ => false,
    }
}

/// `(a: int, t: (*)) { let y = 1; body }`
fn function_definition(p: &mut P<'_>) {
    let m = p.start();
    if p.current() == K::IDENT {
        p.bump();
    }
    p.bump();
    if p.current() != K::R_PAREN {
        loop {
            parameter(p);
            if !p.eat(K::COMMA) {
                break;
            }
        }
    }
    p.expect(K::R_PAREN);
    p.expect(K::L_BRACE);
    while p.current() == K::LET_KW {
        let_statement(p);
    }
    let_value(p);
    p.eat(K::SEMICOLON);
    p.expect(K::R_BRACE);
    p.done(m, K::FUNCTION_DEFINITION);
}

/// `name: type = default`, the default a literal.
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
    } else if matches!(p.current(), K::DYNAMIC_KW) {
        p.bump();
    } else {
        scalar_type_name(p, false);
    }
    p.done(m, K::TYPE);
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
pub(super) fn typeof_type(p: &mut P<'_>) {
    let m = p.start();
    if !p.eat(K::DYNAMIC_KW) {
        p.expect_name();
    }
    p.done(m, K::TYPE);
}

/// `.show tables`: parsed so that the engine can report it.
fn control_command(p: &mut P<'_>) {
    let m = p.start();
    p.bump();
    p.expect_name();
    while p.name_at(0) {
        p.bump_as(K::IDENT);
    }
    p.done(m, K::CONTROL_COMMAND);
}

verus! {

broadcast use group_follows;

} // verus!
