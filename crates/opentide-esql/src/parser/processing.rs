//! The processing commands: what follows a `|`.

use super::commands::{COMMAND_END, at_end, identifier, index_pattern, unknown_command};
use super::expressions::{
    at_reserved, constant, expr, is_literal, map_expression, name_part, name_pattern,
    pattern_token, pattern_word, primary, qualified_name, reserved_word, signed_constant,
};
use super::{
    Item, Reserved, TEXTS, at, at_kw, comma_list, eat, eat_kw, eat_kw_alone, expect, expect_kw,
    keyword, nth_kw, on, on_any, spelled, token_node, word,
};
#[cfg(verus_keep_ghost)]
use super::{eats, lexed, live, partly, ready};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::syntax::SyntaxKind as K;
use opentide_parse::{Parser, TokenSet};
#[cfg(verus_keep_ghost)]
use opentide_parse::{Tok, group_follows};
use vstd::prelude::*;

/// The node of the command the keyword `kw` starts, if it starts one.
#[verus_spec(r =>
    ensures
        r is None ==> forall|t: Seq<Tok>, i: int| #[trigger] g::body(t, i, kw) is None,
)]
fn command_node(kw: K) -> Option<K> {
    proof! { reveal(g::body); reveal(g::derived); reveal(g::dissect); reveal(g::enrich); reveal(g::expr); reveal(g::fill_null); reveal(g::fork); reveal(g::grok); reveal(g::join); reveal(g::limit); reveal(g::list); reveal(g::stats); reveal(g::change_point); reveal(g::completion); reveal(g::dense_vector); reveal(g::extract); reveal(g::fuse); reveal(g::highlight); reveal(g::mmr); reveal(g::rerank); }
    Some(match kw {
        K::WHERE_KW => K::WHERE_COMMAND,
        K::EVAL_KW => K::EVAL_COMMAND,
        K::KEEP_KW => K::KEEP_COMMAND,
        K::DROP_KW => K::DROP_COMMAND,
        K::RENAME_KW => K::RENAME_COMMAND,
        K::SORT_KW => K::SORT_COMMAND,
        K::LIMIT_KW => K::LIMIT_COMMAND,
        K::STATS_KW => K::STATS_COMMAND,
        K::INLINE_KW | K::INLINESTATS_KW => K::INLINE_STATS_COMMAND,
        K::DISSECT_KW => K::DISSECT_COMMAND,
        K::GROK_KW => K::GROK_COMMAND,
        K::ENRICH_KW => K::ENRICH_COMMAND,
        K::MV_EXPAND_KW => K::MV_EXPAND_COMMAND,
        K::LOOKUP_KW | K::LEFT_KW | K::RIGHT_KW | K::FULL_KW => K::JOIN_COMMAND,
        K::CHANGE_POINT_KW => K::CHANGE_POINT_COMMAND,
        K::COMPLETION_KW => K::COMPLETION_COMMAND,
        K::RERANK_KW => K::RERANK_COMMAND,
        K::SAMPLE_KW => K::SAMPLE_COMMAND,
        K::FORK_KW => K::FORK_COMMAND,
        K::FUSE_KW => K::FUSE_COMMAND,
        K::URI_PARTS_KW => K::URI_PARTS_COMMAND,
        K::REGISTERED_DOMAIN_KW => K::REGISTERED_DOMAIN_COMMAND,
        K::USER_AGENT_KW => K::USER_AGENT_COMMAND,
        K::IP_LOCATION_KW => K::IP_LOCATION_COMMAND,
        K::METRICS_INFO_KW => K::METRICS_INFO_COMMAND,
        K::TS_INFO_KW => K::TS_INFO_COMMAND,
        K::TS_COLLAPSE_KW => K::TS_COLLAPSE_COMMAND,
        K::DEDUP_KW => K::DEDUP_COMMAND,
        K::MMR_KW => K::MMR_COMMAND,
        K::HIGHLIGHT_KW => K::HIGHLIGHT_COMMAND,
        K::DENSE_VECTOR_KW => K::DENSE_VECTOR_COMMAND,
        K::FILLNULL_KW => K::FILL_NULL_COMMAND,
        _ => return None,
    })
}

/// One command after a pipe (or in a `FORK` branch).
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::command(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 50nat,
)]
pub(super) fn command(p: &mut Parser<'_>) {
    proof! { g::lemma_command(p@.toks, p@.pos); }
    if on(p, 0, K::COMMAND_WORD) {
        return unknown_command(p);
    }
    let kw = keyword(p);
    let node = match kw {
        Some(kw) => command_node(kw),
        None => None,
    };
    let (Some(kw), Some(node)) = (kw, node) else {
        p.err_recover("expected a command", COMMAND_END);
        return;
    };
    let m = p.start();
    p.bump_as(kw.raw());
    body(p, kw);
    m.complete(p, node.raw());
}

/// What follows the keyword `kw` that starts a command.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::body(old(p)@.toks, old(p)@.pos, kw)),
    decreases old(p)@.left(), 70nat,
)]
fn body(p: &mut Parser<'_>, kw: K) {
    proof! { reveal(g::body); reveal(g::derived); reveal(g::dissect); reveal(g::enrich); reveal(g::expr); reveal(g::fill_null); reveal(g::fork); reveal(g::grok); reveal(g::join); reveal(g::limit); reveal(g::list); reveal(g::stats); }
    match kw {
        K::WHERE_KW => {
            expr(p);
        }
        K::EVAL_KW => comma_list(p, Item::Field),
        K::KEEP_KW | K::DROP_KW => comma_list(p, Item::Pattern),
        K::RENAME_KW => comma_list(p, Item::Rename),
        K::SORT_KW => comma_list(p, Item::Order),
        K::LIMIT_KW => limit(p),
        K::STATS_KW => stats(p, false),
        K::INLINESTATS_KW => stats(p, true),
        K::INLINE_KW => {
            expect_kw(p, K::STATS_KW);
            stats(p, true);
        }
        K::DISSECT_KW => dissect(p),
        K::GROK_KW => {
            primary(p);
            comma_list(p, Item::Text);
        }
        K::ENRICH_KW => enrich(p),
        K::MV_EXPAND_KW => {
            qualified_name(p);
        }
        K::LOOKUP_KW | K::LEFT_KW | K::RIGHT_KW | K::FULL_KW => join(p),
        K::FORK_KW => fork(p),
        K::SAMPLE_KW => signed_constant(p),
        K::METRICS_INFO_KW | K::TS_INFO_KW | K::TS_COLLAPSE_KW | K::DEDUP_KW => {}
        K::FILLNULL_KW => {
            filling(p);
            expect_kw(p, K::ON_KW);
            comma_list(p, Item::Pattern);
        }
        _ => derived(p, kw),
    }
}

/// [`body`], of the commands that add columns a model or a parser computes.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::derived(old(p)@.toks, old(p)@.pos, kw)),
    decreases old(p)@.left(), 60nat,
)]
fn derived(p: &mut Parser<'_>, kw: K) {
    proof! { reveal(g::derived); reveal(g::change_point); reveal(g::completion); reveal(g::dense_vector); reveal(g::extract); reveal(g::fuse); reveal(g::highlight); reveal(g::mmr); reveal(g::rerank); }
    match kw {
        K::CHANGE_POINT_KW => change_point(p),
        K::COMPLETION_KW => completion(p),
        K::RERANK_KW => rerank(p),
        K::FUSE_KW => fuse(p),
        K::URI_PARTS_KW | K::REGISTERED_DOMAIN_KW => extract(p, false),
        K::USER_AGENT_KW | K::IP_LOCATION_KW => extract(p, true),
        K::MMR_KW => mmr(p),
        K::HIGHLIGHT_KW => highlight(p),
        K::DENSE_VECTOR_KW => dense_vector(p),
        // No other keyword starts a command (`command_node`).
        _ => p.error("expected a command"),
    }
}

/// `(kw item (',' item)*)?`
#[verus_spec(
    requires
        ready(*old(p)),
        kw.code() < K::EOF.code(),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::clause(old(p)@.toks, old(p)@.pos, kw, which)),
    decreases old(p)@.left(), 31nat,
)]
fn clause(p: &mut Parser<'_>, kw: K, which: Item) {
    proof! { reveal(g::clause); reveal(g::list); }
    if eat_kw(p, kw) {
        comma_list(p, which);
    }
}

/// `(name '=')? value ('where' filter)?`
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, if filter { g::aggregate(old(p)@.toks, old(p)@.pos) } else { g::field(old(p)@.toks, old(p)@.pos) }),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn field_node(p: &mut Parser<'_>, node: K, filter: bool) {
    proof! { reveal(g::aggregate); reveal(g::expr); reveal(g::field); reveal(g::atom); reveal(g::comparison); reveal(g::conditional); reveal(g::predicate); reveal(g::run); reveal(g::special); reveal(g::assigned); reveal(g::target); }
    let m = p.start();
    if assigned(p) {
        qualified_name(p);
        p.bump();
    }
    expr(p);
    if filter && eat_kw(p, K::WHERE_KW) {
        expr(p);
    }
    m.complete(p, node.raw());
}

/// Whether a field starts with a name and `=`. A bare parameter is a name there
/// (`EVAL ?p = 1`: Elasticsearch's identifierOrParameter).
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == (g::assigned(p@.toks, p@.pos) != p@.pos),
        r ==> p@.cut() || g::assigned(p@.toks, p@.pos) == g::target(p@.toks, p@.pos),
)]
fn assigned(p: &Parser<'_>) -> bool {
    proof! { reveal(g::assigned); reveal(g::target); }
    target_ahead(p)
        && match word(p) {
            Some(text) => {
                !(is_literal(text)
                    || spelled(text, K::NOT_KW)
                    || spelled(text, K::FIRST_KW)
                    || spelled(text, K::LAST_KW))
            }
            None => true,
        }
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, if g::on(old(p)@.toks, old(p)@.pos, K::STRING_LIT) { Some(old(p)@.pos + 1) } else { None }),
)]
pub(super) fn string(p: &mut Parser<'_>) {
    if at(p, K::STRING_LIT) {
        token_node(p, K::STRING_LIT, K::STRING);
    } else {
        p.err_recover("expected a string", COMMAND_END);
    }
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::rename(old(p)@.toks, old(p)@.pos)),
)]
pub(super) fn rename_clause(p: &mut Parser<'_>) {
    proof! { reveal(g::rename); }
    let m = p.start();
    name_pattern(p, Reserved::Rename);
    if eat_kw_alone(p, K::AS_KW) || eat(p, K::EQ) {
        name_pattern(p, Reserved::Rename);
    } else {
        p.error("expected `as` or `=`");
    }
    m.complete(p, K::RENAME_CLAUSE.raw());
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::order(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn order_expression(p: &mut Parser<'_>) {
    proof! { reveal(g::order); reveal(g::expr); }
    let m = p.start();
    expr(p);
    if !eat_kw(p, K::ASC_KW) {
        eat_kw(p, K::DESC_KW);
    }
    if eat_kw(p, K::NULLS_KW) && !eat_kw(p, K::FIRST_KW) {
        expect_kw(p, K::LAST_KW);
    }
    m.complete(p, K::ORDER_EXPRESSION.raw());
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::limit(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 40nat,
)]
fn limit(p: &mut Parser<'_>) {
    proof! { reveal(g::limit); reveal(g::clause); }
    signed_constant(p);
    clause(p, K::BY_KW, Item::Expr);
}

/// `STATS aggregates BY fields`: the aggregates are optional unless `required`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::stats(old(p)@.toks, old(p)@.pos, required)),
    decreases old(p)@.left(), 40nat,
)]
fn stats(p: &mut Parser<'_>, required: bool) {
    proof! { reveal(g::stats); reveal(g::clause); reveal(g::list); }
    if required || !(at_kw(p, K::BY_KW) || at_end(p)) {
        comma_list(p, Item::Aggregate);
    }
    clause(p, K::BY_KW, Item::Field);
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::dissect(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 40nat,
)]
fn dissect(p: &mut Parser<'_>) {
    proof! { reveal(g::dissect); reveal(g::expr); reveal(g::list); }
    primary(p);
    string(p);
    if on_any(p, 0, &TEXTS) {
        comma_list(p, Item::Setting);
    }
}

/// `append_separator = ","`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::plain(old(p)@.toks, old(p)@.pos, Item::Setting)),
)]
pub(super) fn command_option(p: &mut Parser<'_>) {
    proof! { reveal(g::plain); }
    let m = p.start();
    identifier(p);
    expect(p, K::EQ, "expected `=`");
    constant(p);
    m.complete(p, K::COMMAND_OPTION.raw());
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::enrich(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 40nat,
)]
fn enrich(p: &mut Parser<'_>) {
    proof! { reveal(g::enrich); reveal(g::list); }
    policy(p);
    if eat_kw(p, K::ON_KW) {
        name_pattern(p, Reserved::Enrich);
    }
    if eat_kw_alone(p, K::WITH_KW) {
        comma_list(p, Item::Enriched);
    }
}

/// `"p"`, `p` or `_any:p`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::policy(old(p)@.toks, old(p)@.pos)),
)]
fn policy(p: &mut Parser<'_>) {
    proof! { reveal(g::policy); }
    let m = p.start();
    if at(p, K::STRING_LIT) {
        string(p);
    } else if on(p, 1, K::COLON) && at(p, K::POLICY_PART) {
        // Elasticsearch reads `mode:policy` as one word.
        let whole = p.touches(0) && p.touches(1) && on(p, 2, K::POLICY_PART);
        token_node(p, K::POLICY_PART, K::ENRICH_MODE);
        p.bump();
        if whole {
            token_node(p, K::POLICY_PART, K::POLICY_NAME);
        } else {
            p.error(
                "expected the enrich policy right after the `:` of its mode, as in `_any:policy`",
            );
        }
    } else if nth_kw(p, 0, K::ON_KW) || nth_kw(p, 0, K::WITH_KW) {
        // `ENRICH ON a`: the policy is missing, not named `on`.
        p.error("expected an enrich policy");
    } else if at(p, K::POLICY_PART) {
        token_node(p, K::POLICY_PART, K::POLICY_NAME);
    } else {
        p.err_recover("expected an enrich policy", COMMAND_END);
    }
    m.complete(p, K::ENRICH_POLICY.raw());
}

/// `new = old`, or `old`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::enriched(old(p)@.toks, old(p)@.pos)),
)]
pub(super) fn enrich_clause(p: &mut Parser<'_>) {
    proof! { reveal(g::enriched); }
    let clause = p.start();
    name_pattern(p, Reserved::Enrich);
    if eat(p, K::EQ) {
        name_pattern(p, Reserved::Enrich);
    }
    clause.complete(p, K::ENRICH_WITH_CLAUSE.raw());
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::join(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 40nat,
)]
fn join(p: &mut Parser<'_>) {
    proof! { reveal(g::join); reveal(g::list); }
    expect_kw(p, K::JOIN_KW);
    index_pattern(p, Reserved::Join);
    qualifier(p);
    expect_kw(p, K::ON_KW);
    comma_list(p, Item::Expr);
}

/// `(AS? qualifier)?`
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::qualified(old(p)@.toks, old(p)@.pos)),
)]
fn qualifier(p: &mut Parser<'_>) {
    proof! { reveal(g::qualified); reveal(g::reserves); }
    let alias = eat_kw(p, K::AS_KW);
    if alias && nth_kw(p, 0, K::AS_KW) {
        // `LOOKUP JOIN t AS AS ON x`: the second `AS` lexes as source text
        // here and read as the qualifier. A keyword is no qualifier.
        p.err_and_bump("expected a qualifier after `AS`, not `AS`");
    } else if at(p, K::SOURCE_TEXT) && !Reserved::Join.at(p) && !nth_kw(p, 0, K::ON_KW) {
        token_node(p, K::SOURCE_TEXT, K::JOIN_QUALIFIER);
    } else if alias {
        // `AS` takes a qualifier: `LOOKUP JOIN t AS ON x` parsed with no
        // error, where Elasticsearch's grammar needs `AS qualifier` (#1641).
        p.error("expected a qualifier after `AS`");
    }
}

/// `a.b` in a command that lexes its names itself: the `reserved` words are its keywords there,
/// and no other word is one.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::name(old(p)@.toks, old(p)@.pos, reserved)),
)]
pub(super) fn own_name(p: &mut Parser<'_>, reserved: Reserved) {
    proof! { reveal(g::name); }
    proof_decl! { let ghost begun = p@; }
    let m = p.start();
    own_part(p, reserved);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            partly(
                p@,
                begun,
                g::name(begun.toks, begun.pos, reserved),
                if g::on(begun.toks, p@.pos, K::DOT) {
                    g::name(begun.toks, p@.pos + 1, reserved)
                } else {
                    Some(p@.pos)
                },
            ),
            p@.cut() || p@.errors != begun.errors || begun.pos < p@.pos,
        decreases p@.left(),
    ))]
    while eat(p, K::DOT) {
        proof! { reveal(g::name); }
        own_part(p, reserved);
    }
    m.complete(p, K::QUALIFIED_NAME.raw());
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, if g::part(old(p)@.toks, old(p)@.pos, reserved) { Some(old(p)@.pos + 1) } else { None }),
)]
fn own_part(p: &mut Parser<'_>, reserved: Reserved) {
    proof! { reveal(g::reserves); }
    if reserved.at(p) {
        reserved_word(p);
    } else if matches!(reserved, Reserved::ChangePoint) && on(p, 0, K::PARAM) {
        p.err_and_bump("`CHANGE_POINT` takes no parameter for a name");
    } else {
        name_part(p);
    }
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::change_point(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 40nat,
)]
fn change_point(p: &mut Parser<'_>) {
    proof! { reveal(g::change_point); reveal(g::clause); }
    changed(p);
    clause(p, K::BY_KW, Item::Expr);
}

/// `value ON key AS type, pvalue`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::changed(old(p)@.toks, old(p)@.pos)),
)]
fn changed(p: &mut Parser<'_>) {
    proof! { reveal(g::changed); reveal(g::named); }
    own_name(p, Reserved::ChangePoint);
    if eat_kw(p, K::ON_KW) {
        own_name(p, Reserved::ChangePoint);
    }
    if eat_kw(p, K::AS_KW) {
        own_name(p, Reserved::ChangePoint);
        expect(p, K::COMMA, "expected `,` and the name of the p-value");
        own_name(p, Reserved::ChangePoint);
    }
}

/// What a name is made of.
#[verus_spec(ensures forall|k: u16| #[trigger] NAMES@.contains(k) <==> k == K::WORD.code() || k == K::QUOTED_IDENT.code() || k == K::PARAM.code())]
const NAMES: TokenSet = K::set(&[K::WORD, K::QUOTED_IDENT, K::PARAM]);

/// Whether `name.name =` is ahead: a target before the command's operand.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == (g::target(p@.toks, p@.pos) != p@.pos),
)]
fn target_ahead(p: &Parser<'_>) -> bool {
    proof! { reveal(g::target); reveal(g::name); reveal(g::reserves); }
    proof! { p.lemma_length(); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.pos + n <= p@.toks.len() <= usize::MAX,
            n >= 0,
            p@.cut() || g::name(p@.toks, p@.pos, Reserved::Nothing) == g::name(
                p@.toks,
                p@.pos + n,
                Reserved::Nothing,
            ),
        decreases p@.toks.len() - n,
    ))]
    while on_any(p, n, &NAMES) {
        proof! { reveal(g::target); reveal(g::name); reveal(g::reserves); }
        if on(p, n + 1, K::EQ) {
            proof! { lemma_name_ahead(p@.toks, p@.pos + n, Reserved::Nothing); }
            return true;
        }
        if !on(p, n + 1, K::DOT) {
            return false;
        }
        n += 2;
    }
    false
}

/// `(name =)?`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, Some(g::target(old(p)@.toks, old(p)@.pos))),
)]
fn target(p: &mut Parser<'_>) {
    proof! { reveal(g::target); }
    if target_ahead(p) {
        qualified_name(p);
        p.bump();
    }
}

/// `WITH {map}`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::parameters(old(p)@.toks, old(p)@.pos)),
)]
fn named_parameters(p: &mut Parser<'_>) {
    proof! { reveal(g::parameters); }
    if at_kw(p, K::WITH_KW) {
        parameters_node(p);
    }
}

/// [`named_parameters`], at its `WITH`.
#[verus_spec(
    requires
        ready(*old(p)),
        live(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::map(old(p)@.toks, old(p)@.pos + 1)),
        final(p)@.left() < old(p)@.left(),
)]
fn parameters_node(p: &mut Parser<'_>) {
    proof! { reveal(g::map); reveal(g::entries); }
    let m = p.start();
    p.bump_as(K::WITH_KW.raw());
    map_expression(p);
    m.complete(p, K::NAMED_PARAMETERS.raw());
}

/// The value of `FILLNULL`: a constant that is no array and has no unit, or `DEFAULT`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::filling(old(p)@.toks, old(p)@.pos)),
)]
fn filling(p: &mut Parser<'_>) {
    proof! { reveal(g::constant); }
    let signed = on(p, 0, K::MINUS) || on(p, 0, K::PLUS);
    if signed {
        let m = p.start();
        p.bump();
        if at(p, K::NUMBER_LIT) {
            token_node(p, K::NUMBER_LIT, K::NUMBER);
        } else {
            p.error("expected a number");
        }
        m.complete(p, K::UNARY_EXPRESSION.raw());
    } else if on(p, 0, K::NUMBER_LIT) {
        token_node(p, K::NUMBER_LIT, K::NUMBER);
    } else if at_kw(p, K::DEFAULT_KW) {
        p.bump_as(K::DEFAULT_KW.raw());
    } else if on(p, 0, K::L_BRACK) {
        p.error("expected a number, a string, a boolean, `null` or `default`");
    } else {
        constant(p);
    }
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::completion(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 40nat,
)]
fn completion(p: &mut Parser<'_>) {
    proof! { reveal(g::completion); reveal(g::expr); reveal(g::parameters); }
    target(p);
    primary(p);
    if at_kw(p, K::WITH_KW) {
        if on(p, 1, K::L_BRACE) {
            parameters_node(p);
        } else {
            p.bump_as(K::WITH_KW.raw());
            if at_reserved(p) {
                reserved_word(p);
            } else {
                name_part(p);
            }
        }
    }
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::rerank(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 40nat,
)]
fn rerank(p: &mut Parser<'_>) {
    proof! { reveal(g::rerank); reveal(g::list); }
    target(p);
    constant(p);
    expect_kw(p, K::ON_KW);
    comma_list(p, Item::Field);
    named_parameters(p);
}

/// `(a | b) (c)`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::fork(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 65nat,
)]
fn fork(p: &mut Parser<'_>) {
    proof! { reveal(g::fork); reveal(g::commands); }
    proof_decl! { let ghost begun = p@; }
    branch(p);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            partly(
                p@,
                begun,
                g::fork(begun.toks, begun.pos),
                if g::on(begun.toks, p@.pos, K::L_PAREN) {
                    g::fork(begun.toks, p@.pos)
                } else {
                    Some(p@.pos)
                },
            ),
            p@.cut() || p@.errors != begun.errors || begun.pos < p@.pos,
        decreases p@.left(),
    ))]
    while at(p, K::L_PAREN) {
        proof! { reveal(g::fork); reveal(g::commands); }
        branch(p);
    }
}

/// `( command | command )`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, if g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN) { g::then(old(p)@.toks, g::commands(old(p)@.toks, old(p)@.pos + 1), K::R_PAREN) } else { None }),
        live(*old(p)) && g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN) ==> final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 60nat,
)]
fn branch(p: &mut Parser<'_>) {
    let m = p.start();
    if p.enter() {
        expect(p, K::L_PAREN, "expected `(` before a branch");
        commands(p);
        expect(p, K::R_PAREN, "expected `)`");
        p.exit();
    }
    m.complete(p, K::FORK_BRANCH.raw());
}

/// `command | command`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::commands(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 55nat,
)]
fn commands(p: &mut Parser<'_>) {
    proof! { reveal(g::commands); reveal(g::command); }
    proof_decl! { let ghost begun = p@; }
    command(p);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            partly(
                p@,
                begun,
                g::commands(begun.toks, begun.pos),
                if g::on(begun.toks, p@.pos, K::PIPE) {
                    g::commands(begun.toks, p@.pos + 1)
                } else {
                    Some(p@.pos)
                },
            ),
            p@.cut() || p@.errors != begun.errors || begun.pos < p@.pos,
        decreases p@.left(),
    ))]
    while eat(p, K::PIPE) {
        proof! { reveal(g::commands); reveal(g::command); }
        command(p);
    }
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::fuse(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 40nat,
)]
fn fuse(p: &mut Parser<'_>) {
    proof! { reveal(g::fuse); reveal(g::fused); reveal(g::maps); }
    if on_any(p, 0, &TEXTS) && !Reserved::Fuse.at(p) {
        identifier(p);
    }
    fused(p);
    // After a `WITH` Elasticsearch lexes an expression: `KEY` is a word there, and starts no clause.
    proof_decl! { let ghost begun = p@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            partly(p@, begun, g::maps(begun.toks, begun.pos), g::maps(begun.toks, p@.pos)),
        decreases p@.left(),
    ))]
    while at_kw(p, K::WITH_KW) {
        proof! { reveal(g::fuse); reveal(g::fused); reveal(g::maps); }
        parameters_node(p);
    }
}

/// `SCORE BY a KEY BY b, c GROUP BY d`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::fused(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 39nat,
)]
fn fused(p: &mut Parser<'_>) {
    proof! { reveal(g::fused); reveal(g::list); }
    proof_decl! { let ghost begun = p@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            partly(p@, begun, g::fused(begun.toks, begun.pos), g::fused(begun.toks, p@.pos)),
        ensures
            ready(*p),
            p@.reads(begun, g::fused(begun.toks, begun.pos)),
        decreases p@.left(),
    ))]
    loop {
        proof! { reveal(g::fused); reveal(g::list); }
        if eat_kw(p, K::SCORE_KW) || eat_kw(p, K::GROUP_KW) {
            expect_kw(p, K::BY_KW);
            own_name(p, Reserved::Fuse);
        } else if eat_kw(p, K::KEY_KW) {
            expect_kw(p, K::BY_KW);
            comma_list(p, Item::Key);
        } else {
            break;
        }
    }
}

/// `target = input`: `URI_PARTS`, `REGISTERED_DOMAIN`, and `USER_AGENT` and `IP_LOCATION`, which
/// take parameters.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::extract(old(p)@.toks, old(p)@.pos, parametric)),
    decreases old(p)@.left(), 40nat,
)]
fn extract(p: &mut Parser<'_>, parametric: bool) {
    proof! { reveal(g::extract); reveal(g::expr); }
    qualified_name(p);
    expect(p, K::EQ, "expected `=`");
    primary(p);
    if parametric {
        named_parameters(p);
    }
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::mmr(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 40nat,
)]
fn mmr(p: &mut Parser<'_>) {
    proof! { reveal(g::mmr); reveal(g::expr); }
    if !at_kw(p, K::ON_KW) {
        if Reserved::Mmr.at(p) {
            reserved_word(p);
        } else {
            primary(p);
        }
    }
    expect_kw(p, K::ON_KW);
    own_name(p, Reserved::Mmr);
    expect_kw(p, K::LIMIT_KW);
    whole_number(p);
    named_parameters(p);
}

/// The whole number after `LIMIT` in `MMR`, which may have a sign.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::whole(old(p)@.toks, old(p)@.pos)),
)]
fn whole_number(p: &mut Parser<'_>) {
    if on(p, 0, K::MINUS) || on(p, 0, K::PLUS) {
        let m = p.start();
        p.bump();
        unsigned_number(p);
        m.complete(p, K::UNARY_EXPRESSION.raw());
    } else {
        unsigned_number(p);
    }
}

/// The digits of [`whole_number`].
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, if g::on(old(p)@.toks, old(p)@.pos, K::NUMBER_LIT) && g::digits(old(p)@.toks[old(p)@.pos].text) { Some(old(p)@.pos + 1) } else { None }),
)]
fn unsigned_number(p: &mut Parser<'_>) {
    if at(p, K::NUMBER_LIT) && is_digits(p.current_text()) {
        token_node(p, K::NUMBER_LIT, K::NUMBER);
    } else {
        p.err_recover("expected a whole number", COMMAND_END);
    }
}

/// Whether `text` is decimal digits alone. Trusted: Verus has no contract for the iterator.
// unproved(library): vstd has no contract for the bytes' iterator's `all`
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == g::digits(text@))]
fn is_digits(text: &str) -> bool {
    text.bytes().all(|b| b.is_ascii_digit())
}

/// `prefix = "s"` before the query of `HIGHLIGHT`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::prefix(old(p)@.toks, old(p)@.pos)),
)]
fn prefix(p: &mut Parser<'_>) {
    proof! { reveal(g::prefix); }
    if on_any(p, 0, &TEXTS) && on(p, 1, K::EQ) && !at_reserved(p) {
        identifier(p);
        p.bump();
        string(p);
    }
}

/// A pattern after `HIGHLIGHT ... ON`. Elasticsearch lexes it as an expression, where `*` is a
/// token of its own: words and stars in any order after the first star, blanks and all.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::star_pattern(old(p)@.toks, old(p)@.pos)),
)]
pub(super) fn highlight_pattern(p: &mut Parser<'_>) {
    proof! { reveal(g::star_pattern); }
    proof_decl! { let ghost begun = p@; }
    let m = p.start();
    highlight_part(p);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            partly(
                p@,
                begun,
                g::star_pattern(begun.toks, begun.pos),
                if g::on(begun.toks, p@.pos, K::DOT) {
                    g::star_pattern(begun.toks, p@.pos + 1)
                } else {
                    Some(p@.pos)
                },
            ),
            p@.cut() || p@.errors != begun.errors || begun.pos < p@.pos,
        decreases p@.left(),
    ))]
    while eat(p, K::DOT) {
        proof! { reveal(g::star_pattern); }
        highlight_part(p);
    }
    m.complete(p, K::NAME_PATTERN.raw());
}

/// A parameter, `name`, or `name? '*' (name | '*')*`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::star_piece(old(p)@.toks, old(p)@.pos)),
)]
fn highlight_part(p: &mut Parser<'_>) {
    proof! { reveal(g::star_piece); }
    if on(p, 0, K::PARAM) {
        return token_node(p, K::PARAM, K::PARAMETER);
    }
    if at_reserved(p) {
        return reserved_word(p);
    }
    let named = on_any(p, 0, &TEXTS);
    if !(on(p, 0, K::STAR_TOKEN) || named && on(p, 1, K::STAR_TOKEN)) {
        return pattern_word(p);
    }
    proof_decl! { let ghost begun = p@; }
    let m = p.start();
    pattern_token(p);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            p@.follows(begun),
            p@.level(begun),
            p@.cut() || p@.errors == begun.errors && begun.pos < p@.pos && g::starred(
                begun.toks,
                begun.pos + 1,
            ) == g::starred(begun.toks, p@.pos),
        decreases p@.left(),
    ))]
    while on(p, 0, K::STAR_TOKEN) || on_any(p, 0, &TEXTS) && !at_reserved(p) {
        proof! { reveal(g::star_piece); }
        pattern_token(p);
    }
    m.complete(p, K::ID_PATTERN.raw());
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::highlight(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 40nat,
)]
fn highlight(p: &mut Parser<'_>) {
    proof! { reveal(g::highlight); reveal(g::clause); reveal(g::expr); }
    prefix(p);
    if !(at_kw(p, K::ON_KW) || at_kw(p, K::WITH_KW) || at_end(p)) {
        expr(p);
    }
    clause(p, K::ON_KW, Item::Starred);
    named_parameters(p);
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::dense_vector(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 40nat,
)]
fn dense_vector(p: &mut Parser<'_>) {
    proof! { reveal(g::dense_vector); reveal(g::clause); reveal(g::list); }
    // `suffix = "s" ON a, b` names a field for each of its own.
    let suffix = !on(p, 0, K::PARAM) && on(p, 1, K::EQ);
    target(p);
    if at(p, K::STRING_LIT) {
        string(p);
        if suffix {
            clause(p, K::ON_KW, Item::Name);
        }
    } else if !(at_kw(p, K::WITH_KW) || at_end(p)) {
        comma_list(p, Item::Name);
    }
    named_parameters(p);
}

verus! {

broadcast use group_follows;

/// A name ends past where it starts.
proof fn lemma_name_ahead(t: Seq<Tok>, i: int, which: Reserved)
    ensures
        g::name(t, i, which) matches Some(e) ==> i < e <= t.len(),
    decreases g::left(t, i),
{
    reveal(g::name);
    if g::part(t, i, which) && g::on(t, i + 1, K::DOT) {
        lemma_name_ahead(t, i + 2, which);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::is_digits;

    #[test]
    fn digits_are_ascii_digits_alone() {
        for text in ["0", "9", "0123456789", ""] {
            assert!(is_digits(text), "{text}");
        }
        for text in ["1.0", "1e3", "-1", " 1", "/", ":", "\u{661}", "1\u{661}"] {
            assert!(!is_digits(text), "{text}");
        }
    }
}
