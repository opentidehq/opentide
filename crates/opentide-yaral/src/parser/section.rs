//! Rules, searches and their sections. A section is its label, `:` and a
//! body that runs to the next label or the closing brace; the grammar takes
//! the sections in any order (the engine reports their order).

#[cfg(verus_keep_ghost)]
use super::{OR, eats, lexed, read, ready, within};
use super::{P, expr};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::syntax::SyntaxKind as K;
use opentide_parse::TokenSet;
#[cfg(verus_keep_ghost)]
use opentide_parse::{Cursor, Tok, group_follows};
use vstd::prelude::*;

/// Where junk in a body ends: a section label, a closing brace, the next rule.
#[verus_spec(ensures
    forall|k: u16|
        #[trigger] BODY_STOP@.contains(k) ==> labels(k) || k == K::R_BRACE.code() || k
            == K::RULE_KW.code(),
)]
const BODY_STOP: TokenSet = K::set(&[
    K::META_KW,
    K::SETUP_KW,
    K::EVENTS_KW,
    K::MATCH_KW,
    K::OUTCOME_KW,
    K::CONDITION_KW,
    K::OPTIONS_KW,
    K::EXPORT_KW,
    K::DEDUP_KW,
    K::ORDER_KW,
    K::LIMIT_KW,
    K::SELECT_KW,
    K::UNSELECT_KW,
    K::R_BRACE,
    K::RULE_KW,
]);

/// Nothing but the end stops junk that follows a whole file.
#[verus_spec(ensures forall|k: u16| !#[trigger] NOTHING@.contains(k))]
const NOTHING: TokenSet = K::set(&[]);

/// Whether the label of a section is at the cursor.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::label(p@.toks, p@.pos),
)]
fn at_label(p: &P<'_>) -> bool {
    matches!(
        p.current(),
        K::META_KW
            | K::SETUP_KW
            | K::EVENTS_KW
            | K::MATCH_KW
            | K::OUTCOME_KW
            | K::CONDITION_KW
            | K::OPTIONS_KW
            | K::EXPORT_KW
            | K::DEDUP_KW
            | K::ORDER_KW
            | K::LIMIT_KW
            | K::SELECT_KW
            | K::UNSELECT_KW
    )
}

/// `SourceFile`: rules, or else a search.
#[verus_spec(
    requires
        ready(*old(p)),
        lexed(old(p)@.toks),
        old(p)@.pos == 0,
        old(p)@.errors.len() == 0,
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        judged(final(p)@, old(p)@, g::accepts(old(p)@.toks)),
)]
pub(super) fn source_file(p: &mut P<'_>) {
    let file = p.start();
    if p.at(K::RULE_KW) {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ready(*p),
                lexed(p@.toks),
                p@.follows(old(p)@),
                p@.level(old(p)@),
                old(p)@.pos == 0,
                p@.cut() || g::on(p@.toks, 0, K::RULE_KW),
                p@.cut() || if p@.errors == old(p)@.errors {
                    g::rules(p@.toks, 0) == g::rules(p@.toks, p@.pos)
                } else {
                    p@.errors.len() > old(p)@.errors.len() && !g::rules(p@.toks, 0)
                },
            decreases p@.left(),
        ))]
        while p.at(K::RULE_KW) {
            rule(p);
        }
    } else if p.at(K::STAGE_KW) || at_label(p) || expr::at_statement_start(p) {
        search_query(p);
    }
    proof! {
        let t = p@.toks;
        assert(g::rules(t, t.len() as int));
        if !p@.cut() && p@.errors == old(p)@.errors {
            if g::on(t, 0, K::RULE_KW) {
                assert(!g::on(t, p@.pos, K::RULE_KW));
                assert(g::rules(t, p@.pos) == (p@.pos == t.len()));
            } else if t.len() > 0 {
                assert(g::accepts(t) == g::search(t, 0));
            }
        }
    }
    proof_decl! { let ghost middle = p@; }
    if !p.at_eof() {
        p.err_until("unexpected text", NOTHING);
    }
    proof! {
        let t = p@.toks;
        assert(p@.follows(middle) && middle.follows(old(p)@));
        assert(!p@.cut() ==> !middle.cut());
        assert(!p@.cut() && middle.errors != old(p)@.errors ==> !g::accepts(t));
        assert(!p@.cut() && middle.errors == old(p)@.errors && p@.errors != middle.errors ==> !g::accepts(t));
        assert(!p@.cut() && p@.errors == old(p)@.errors ==> g::accepts(t));
    }
    p.done(file, K::SOURCE_FILE);
}

/// `rule name { sections }`. The name may be spelled like a keyword.
#[verus_spec(
    requires
        ready(*old(p)),
        lexed(old(p)@.toks),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::RULE_KW),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::rule(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
)]
fn rule(p: &mut P<'_>) {
    let m = p.start();
    p.bump();
    if p.current().is_word() {
        let name = p.start();
        p.bump_name();
        p.done(name, K::RULE_NAME);
    } else {
        p.error("expected a rule name");
    }
    p.expect(K::L_BRACE);
    sections(p);
    p.expect(K::R_BRACE);
    p.done(m, K::RULE_DECLARATION);
}

/// Sections up to a closing brace, the next rule or the end of the input;
/// anything else is one error up to the next label.
#[verus_spec(
    requires
        ready(*old(p)),
        lexed(old(p)@.toks),
    ensures
        ready(*final(p)),
        bodied(final(p)@, old(p)@, g::sections(old(p)@.toks, old(p)@.pos)),
)]
fn sections(p: &mut P<'_>) {
    proof_decl! { let ghost whole = g::sections(p@.toks, p@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            lexed(p@.toks),
            p@.follows(old(p)@),
            p@.level(old(p)@),
            p@.cut() || if p@.errors == old(p)@.errors {
                whole == g::sections(p@.toks, p@.pos)
            } else {
                p@.errors.len() > old(p)@.errors.len() && g::then(p@.toks, whole, K::R_BRACE) is None
            },
        ensures
            ready(*p),
            bodied(p@, old(p)@, whole),
        decreases p@.left(),
    ))]
    while !p.at_eof() && !p.at(K::R_BRACE) && !p.at(K::RULE_KW) {
        let before = p.position();
        if at_label(p) {
            section(p);
        } else {
            p.err_until("expected a section such as `events:`", BODY_STOP);
        }
        // Only a limit leaves a turn that consumed nothing.
        if p.position() == before {
            break;
        }
    }
}

/// A search: `stage` blocks, the events of the root stage with no `events:`
/// label, then its sections.
#[verus_spec(
    requires
        ready(*old(p)),
        lexed(old(p)@.toks),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        final(p)@.cut() || final(p)@.ended(),
        judged(final(p)@, old(p)@, g::search(old(p)@.toks, old(p)@.pos)),
)]
fn search_query(p: &mut P<'_>) {
    let m = p.start();
    proof_decl! { let ghost whole = g::search(old(p)@.toks, old(p)@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            lexed(p@.toks),
            p@.follows(old(p)@),
            p@.level(old(p)@),
            p@.cut() || if p@.errors == old(p)@.errors {
                whole == g::search(p@.toks, p@.pos)
            } else {
                p@.errors.len() > old(p)@.errors.len() && !whole
            },
        decreases p@.left(),
    ))]
    while p.at(K::STAGE_KW) {
        stage(p);
    }
    proof_decl! {
        let ghost begun = p@;
        let ghost errors = old(p)@.errors;
        let ghost t = p@.toks;
        let ghost starts = g::starts(t, p@.pos) || g::label(t, p@.pos);
    }
    proof! {
        assert(p@.cut() || p@.errors != errors || whole == (starts && g::body(t, p@.pos) == Some(
            t.len() as int,
        )));
    }
    if !search_body(p) {
        p.error("expected the events or a section of the search after its stages");
    }
    proof! {
        if !p@.cut() && p@.errors == errors {
            assert(begun.errors == errors);
            assert(g::body(p@.toks, begun.pos) == Some(p@.pos));
            assert(g::sections(p@.toks, p@.pos) == Some(p@.pos));
        }
    }
    proof_decl! { let ghost middle = p@; }
    root_sections(p);
    proof! {
        assert(p@.follows(middle) && middle.follows(begun) && begun.follows(old(p)@));
        assert(!p@.cut() ==> !middle.cut());
        assert(!p@.cut() ==> !begun.cut());
        assert(!p@.cut() && begun.errors != errors ==> !whole);
        assert(!p@.cut() && begun.errors == errors && middle.errors != errors ==> !whole);
        assert(!p@.cut() && middle.errors == errors && p@.errors != errors ==> !whole);
        assert(!p@.cut() && p@.errors == errors ==> whole);
    }
    p.done(m, K::SEARCH_QUERY);
}

/// The sections of a search's root, up to the end of the input: it has no
/// closing brace.
#[verus_spec(
    requires
        ready(*old(p)),
        lexed(old(p)@.toks),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        final(p)@.cut() || final(p)@.ended(),
        judged(
            final(p)@,
            old(p)@,
            g::sections(old(p)@.toks, old(p)@.pos) == Some(old(p)@.toks.len() as int),
        ),
)]
fn root_sections(p: &mut P<'_>) {
    proof_decl! { let ghost whole = g::sections(p@.toks, p@.pos) == Some(p@.toks.len() as int); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            lexed(p@.toks),
            p@.follows(old(p)@),
            p@.level(old(p)@),
            p@.cut() || if p@.errors == old(p)@.errors {
                whole == (g::sections(p@.toks, p@.pos) == Some(p@.toks.len() as int))
            } else {
                p@.errors.len() > old(p)@.errors.len() && !whole
            },
        ensures
            ready(*p),
            p@.follows(old(p)@),
            p@.level(old(p)@),
            p@.cut() || p@.ended(),
            judged(p@, old(p)@, whole),
        decreases p@.left(),
    ))]
    while !p.at_eof() {
        let before = p.position();
        if at_label(p) {
            section(p);
        } else {
            p.err_until("expected a section such as `events:`", BODY_STOP);
            if p.at(K::R_BRACE) || p.at(K::RULE_KW) {
                p.err_until("unexpected text", NOTHING);
            }
        }
        // Only a limit leaves a turn that consumed nothing.
        if p.position() == before {
            break;
        }
    }
}

/// Events with no label, then sections up to a closing brace.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::body(old(p)@.toks, old(p)@.pos)),
        final(p)@.cut() || r == (g::starts(old(p)@.toks, old(p)@.pos) || g::label(old(p)@.toks, old(p)@.pos)),
        final(p)@.cut() || final(p)@.errors != old(p)@.errors || !g::label(
            final(p)@.toks,
            final(p)@.pos,
        ),
)]
fn search_body(p: &mut P<'_>) -> bool {
    let found = expr::at_statement_start(p) || at_label(p);
    if expr::at_statement_start(p) {
        let events = p.start();
        statements(p);
        p.done(events, K::SEARCH_EVENTS);
    }
    proof_decl! { let ghost whole = g::body(old(p)@.toks, old(p)@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            whole == g::body(old(p)@.toks, old(p)@.pos),
            within(p@, old(p)@, whole, g::sections(p@.toks, p@.pos)),
        decreases p@.left(),
    ))]
    while at_label(p) {
        section(p);
    }
    found
}

/// `stage name { body }`.
#[verus_spec(
    requires
        ready(*old(p)),
        lexed(old(p)@.toks),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::STAGE_KW),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::stage(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
)]
fn stage(p: &mut P<'_>) {
    let m = p.start();
    p.bump();
    if p.at(K::IDENT) {
        let name = p.start();
        p.bump();
        p.done(name, K::STAGE_NAME);
    } else {
        p.error("expected a stage name");
    }
    p.expect(K::L_BRACE);
    search_body(p);
    sections(p);
    p.expect(K::R_BRACE);
    p.done(m, K::STAGE);
}

/// One section: its label, `:` and its body.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::label(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::section(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
)]
fn section(p: &mut P<'_>) {
    let m = p.start();
    let kind = p.current();
    p.bump();
    p.expect(K::COLON);
    let node = match kind {
        K::META_KW => {
            meta(p);
            K::META_SECTION
        }
        K::OPTIONS_KW => {
            options(p);
            K::OPTIONS_SECTION
        }
        K::SETUP_KW => {
            setup(p);
            K::SETUP_SECTION
        }
        K::MATCH_KW => {
            match_clause(p);
            K::MATCH_SECTION
        }
        K::DEDUP_KW => {
            expr_list(p);
            K::DEDUP_SECTION
        }
        K::SELECT_KW => {
            expr_list(p);
            K::SELECT_SECTION
        }
        K::UNSELECT_KW => {
            expr_list(p);
            K::UNSELECT_SECTION
        }
        K::ORDER_KW => {
            order(p);
            K::ORDER_SECTION
        }
        K::LIMIT_KW => {
            p.eat(K::INTEGER);
            K::LIMIT_SECTION
        }
        _ => {
            statements(p);
            match kind {
                K::EVENTS_KW => K::EVENTS_SECTION,
                K::OUTCOME_KW => K::OUTCOME_SECTION,
                K::CONDITION_KW => K::CONDITION_SECTION,
                _ => K::EXPORT_SECTION,
            }
        }
    };
    p.done(m, node);
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::statements(old(p)@.toks, old(p)@.pos)),
)]
fn statements(p: &mut P<'_>) {
    proof_decl! { let ghost whole = g::statements(old(p)@.toks, old(p)@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            whole == g::statements(old(p)@.toks, old(p)@.pos),
            within(p@, old(p)@, whole, g::statements(p@.toks, p@.pos)),
        ensures
            ready(*p),
            p@.reads(old(p)@, whole),
        decreases p@.left(),
    ))]
    while expr::at_statement_start(p) {
        let before = p.position();
        expr::statement(p);
        // Only a limit leaves a turn that consumed nothing.
        if p.position() == before {
            break;
        }
    }
}

/// A value of `meta` and `options`: a literal, or a bare name.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, if g::value(old(p)@.toks, old(p)@.pos) {
            Some(old(p)@.pos + 1)
        } else {
            None
        }),
)]
fn setting_value(p: &mut P<'_>) {
    let m = p.start();
    match p.current() {
        K::STRING
        | K::RAW_STRING
        | K::INTEGER
        | K::FLOAT
        | K::DURATION
        | K::TRUE_KW
        | K::FALSE_KW => {
            p.bump();
            p.done(m, K::LITERAL);
        }
        K::IDENT => {
            p.bump();
            p.done(m, K::NAME_REF);
        }
        _ => {
            p.abandon(m);
            p.error("expected a value: a string, a number, a duration, `true`, `false` or a name");
        }
    }
}

/// `key = value`, a key being any word that is not a section label.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::meta(old(p)@.toks, old(p)@.pos)),
)]
fn meta(p: &mut P<'_>) {
    proof_decl! { let ghost whole = g::meta(old(p)@.toks, old(p)@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            whole == g::meta(old(p)@.toks, old(p)@.pos),
            within(p@, old(p)@, whole, g::meta(p@.toks, p@.pos)),
        decreases p@.left(),
    ))]
    while p.current().is_word() && !at_label(p) {
        entry(p, K::META_ENTRY, K::META_KEY);
    }
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::options(old(p)@.toks, old(p)@.pos)),
)]
fn options(p: &mut P<'_>) {
    proof_decl! { let ghost whole = g::options(old(p)@.toks, old(p)@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            whole == g::options(old(p)@.toks, old(p)@.pos),
            within(p@, old(p)@, whole, g::options(p@.toks, p@.pos)),
        decreases p@.left(),
    ))]
    while p.at(K::IDENT) {
        entry(p, K::OPTION_ENTRY, K::OPTION_KEY);
    }
}

#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, if g::entry(old(p)@.toks, old(p)@.pos) {
            Some(old(p)@.pos + 3)
        } else {
            None
        }),
        final(p)@.left() < old(p)@.left(),
)]
fn entry(p: &mut P<'_>, node: K, key: K) {
    let m = p.start();
    let k = p.start();
    p.bump_name();
    p.done(k, key);
    p.expect(K::EQ);
    setting_value(p);
    p.done(m, node);
}

/// The operations and statements of `setup`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::setup(old(p)@.toks, old(p)@.pos)),
)]
fn setup(p: &mut P<'_>) {
    proof_decl! { let ghost whole = g::setup(old(p)@.toks, old(p)@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            whole == g::setup(old(p)@.toks, old(p)@.pos),
            within(p@, old(p)@, whole, g::setup(p@.toks, p@.pos)),
        ensures
            ready(*p),
            p@.reads(old(p)@, whole),
        decreases p@.left(),
    ))]
    while expr::at_statement_start(p) {
        let before = p.position();
        operation(p);
        // Only a limit leaves a turn that consumed nothing.
        if p.position() == before {
            break;
        }
    }
}

/// `graph_override (join)`, `graph_exclude (join)`, `graph_append [..]`, or a
/// statement.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::operation(old(p)@.toks, old(p)@.pos)),
)]
fn operation(p: &mut P<'_>) {
    let overrides = p.at_word(0, "graph_override");
    if overrides || p.at_word(0, "graph_exclude") {
        let m = p.start();
        p.bump_word(if overrides {
            K::GRAPH_OVERRIDE_KW
        } else {
            K::GRAPH_EXCLUDE_KW
        });
        p.expect(K::L_PAREN);
        expr::expr(p);
        p.expect(K::R_PAREN);
        p.done(m, K::GRAPH_JOIN);
    } else if p.at_word(0, "graph_append") {
        let m = p.start();
        p.bump_word(K::GRAPH_APPEND_KW);
        if p.at(K::L_BRACK) {
            expr::array(p);
        } else {
            p.error("expected `[`");
        }
        p.done(m, K::GRAPH_APPEND);
    } else {
        expr::statement(p);
    }
}

/// `$a, $b over 5m before $pivot`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::matching(old(p)@.toks, old(p)@.pos)),
)]
fn match_clause(p: &mut P<'_>) {
    if !(p.at(K::VAR_TOKEN) || (p.at(K::IDENT) && expr::is_accessor(p.nth(1)))) {
        return;
    }
    let m = p.start();
    proof_decl! { let ghost whole = g::fields(old(p)@.toks, old(p)@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, whole, g::fields(p@.toks, p@.pos)),
        ensures
            ready(*p),
            p@.reads(old(p)@, whole),
        decreases p@.left(),
    ))]
    loop {
        expr::field_ref(p);
        if !p.eat(K::COMMA) {
            break;
        }
    }
    if p.at(K::OVER_KW) || p.at(K::BY_KW) {
        window(p);
    }
    p.done(m, K::MATCH_CLAUSE);
}

/// `over 5m`, `by every 1 hour`, `over 5m after $pivot`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::window(old(p)@.toks, old(p)@.pos + 1)),
)]
fn window(p: &mut P<'_>) {
    let m = p.start();
    p.bump();
    if p.at_word(0, "every") {
        p.bump_word(K::EVERY_KW);
    }
    if p.at_word(0, "first") {
        p.bump_word(K::FIRST_KW);
    }
    length(p);
    pivot(p);
    p.done(m, K::MATCH_WINDOW);
}

/// `5m`, `1 hour`, `day`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::length(old(p)@.toks, old(p)@.pos)),
)]
fn length(p: &mut P<'_>) {
    if !p.eat(K::DURATION) {
        p.eat(K::INTEGER);
        if p.at(K::IDENT) {
            let unit = p.start();
            p.bump();
            p.done(unit, K::TIME_UNIT);
        } else {
            p.error("expected a duration such as `5m`");
        }
    }
}

/// `before $pivot`, `after $pivot`, or nothing.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::pivot(old(p)@.toks, old(p)@.pos)),
)]
fn pivot(p: &mut P<'_>) {
    if p.at(K::BEFORE_KW) || p.at(K::AFTER_KW) {
        p.bump();
        if p.at(K::VAR_TOKEN) {
            expr::leaf(p, K::VARIABLE);
        } else {
            p.error("expected a variable such as `$e`");
        }
    }
}

/// `a, b, c`, or nothing.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, if g::starts(old(p)@.toks, old(p)@.pos) {
            g::list(old(p)@.toks, old(p)@.pos)
        } else {
            Some(old(p)@.pos)
        }),
)]
fn expr_list(p: &mut P<'_>) {
    if !expr::at_statement_start(p) {
        return;
    }
    proof_decl! { let ghost whole = g::list(old(p)@.toks, old(p)@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, whole, g::list(p@.toks, p@.pos)),
        ensures
            ready(*p),
            p@.reads(old(p)@, whole),
        decreases p@.left(),
    ))]
    loop {
        expr::expr(p);
        if !p.eat(K::COMMA) {
            break;
        }
    }
}

/// `a asc, b desc`, or nothing.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, if g::starts(old(p)@.toks, old(p)@.pos) {
            g::order(old(p)@.toks, old(p)@.pos)
        } else {
            Some(old(p)@.pos)
        }),
)]
fn order(p: &mut P<'_>) {
    if !expr::at_statement_start(p) {
        return;
    }
    proof_decl! { let ghost whole = g::order(old(p)@.toks, old(p)@.pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, whole, g::order(p@.toks, p@.pos)),
        ensures
            ready(*p),
            p@.reads(old(p)@, whole),
        decreases p@.left(),
    ))]
    loop {
        let m = p.start();
        expr::expr(p);
        if !p.eat(K::ASC_KW) {
            p.eat(K::DESC_KW);
        }
        p.done(m, K::ORDER_ITEM);
        if !p.eat(K::COMMA) {
            break;
        }
    }
}

// What the functions above are proved against, with `crate::grammar`.
verus! {

broadcast use group_follows;

/// Whether `k` is the kind of a section's label.
spec fn labels(k: u16) -> bool {
    k == K::META_KW.code() || k == K::SETUP_KW.code() || k == K::EVENTS_KW.code() || k
        == K::MATCH_KW.code() || k == K::OUTCOME_KW.code() || k == K::CONDITION_KW.code() || k
        == K::OPTIONS_KW.code() || k == K::EXPORT_KW.code() || k == K::DEDUP_KW.code() || k
        == K::ORDER_KW.code() || k == K::LIMIT_KW.code() || k == K::SELECT_KW.code() || k
        == K::UNSELECT_KW.code()
}

/// What the errors since `old` say of a rule that goes up to the end.
pub(super) open spec fn judged(new: Cursor, old: Cursor, accepts: bool) -> bool {
    new.cut() || if new.errors == old.errors {
        accepts
    } else {
        new.errors.len() > old.errors.len() && !accepts
    }
}

/// After the sections between braces: with no error, `whole` ends here; with
/// one, no closing brace follows them.
spec fn bodied(new: Cursor, old: Cursor, whole: Option<int>) -> bool {
    &&& new.follows(old)
    &&& new.level(old)
    &&& new.cut() || if new.errors == old.errors {
        whole == Some(new.pos)
    } else {
        new.errors.len() > old.errors.len() && g::then(new.toks, whole, K::R_BRACE) is None
    }
}

} // verus!
