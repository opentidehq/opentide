//! The proofs of the full-text matches.

#[cfg(verus_keep_ghost)]
use super::coded::{lemma_full_text, lemma_match_shape};
#[cfg(verus_keep_ghost)]
use super::fits::{
    calls, cols_of, covered, everywhere, fits, gives_call, gives_expr, steady, typed,
};
#[cfg(verus_keep_ghost)]
use super::expr::{Lower, Stands};
#[cfg(verus_keep_ghost)]
use super::expr_proof::lemma_as_value;
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
#[cfg(verus_keep_ghost)]
use super::value::{Ty, Val};
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::answer;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{as_known, may_be, only};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_truth, stays_worth};
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Call, Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_kuery::reading::Reader;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

verus! {

/// The name of the box of a match no node says.
pub(super) open spec fn match_name(phrase: bool) -> Text {
    if phrase {
        "MATCH_PHRASE"@
    } else {
        "MATCH"@
    }
}

/// What the engine answers of such a match, as a truth value.
pub(super) open spec fn match_box(e: Env, phrase: bool, a: Value, b: Value) -> Truth {
    meaning::as_truth(answer(e, match_name(phrase), seq![a, b]))
}

/// A part of a second is written by one more character or by those before it.
pub(super) proof fn lemma_fraction_push(s: Text, c: char)
    ensures
        meaning::has_fraction(s.push(c)) == (meaning::has_fraction(s) || c == '.' || c == ','),
{
    let longer = s.push(c);
    assert forall|x: char| #[trigger] longer.contains(x) <==> s.contains(x) || x == c by {
        if s.contains(x) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert(longer[i] == x);
        }
        if x == c {
            assert(longer[s.len() as int] == x);
        }
    }
}

// KQL and QSTR ---------------------------------------------------------------------
/// Whether an expression stands by itself, with no parentheses and no `+` around it.
pub(super) open spec fn standing(of: Expr) -> bool {
    of.at.start == of.outer.start && of.at.end == of.outer.end
}

/// Whether a question and a world are those of one run.
pub(super) open spec fn one_run(q: Asked, w: World) -> bool {
    q.env == w.env && q.own == w.module.tokenizers && q.now == w.run.now
}

/// What the lowering of `KQL` and `QSTR` is told of the readers of the query
/// they hold, which the meaning does not say (`kql_reading` and `lucene_holds` are
/// open there). Elasticsearch reads the text with Kibana's KQL and with Lucene's
/// query string, which `kuery` and `lucene` prove:
///
/// - The lowering reads a call of one text, where the columns are open and the
///   text stands by itself. Else it asks the engine, and the meaning does not: a
///   `KQL` of such a text is left out of the theorem, and a `QSTR` too, with a
///   text that Lucene's reader refuses, which Elasticsearch refuses as well.
/// - `kql_reading` has a clause where the reader has one, and the clause holds
///   for an event as `kuery`'s meaning says of it. `lucene_holds` is `lucene`'s.
///
/// What it trusts, by name: `opentide_kuery::reading` and `opentide_lucene::reading`
/// read these texts as `kql_reading` and `lucene_holds` do, which the cases of
/// `esql.json` with `KQL` and `QSTR` hold.
pub(super) open spec fn agrees_held(q: Asked, c: Call) -> bool {
    (c.name@ == "kql"@ || c.name@ == "qstr"@) && c.args@.len() == 1 ==> match meaning::written_text(
        c,
        0,
    ) {
        Some(text) => if c.name@ == "kql"@ {
            let read = crate::kuery::tree_of(text, Reader::Elasticsearch);
            &&& meaning::kql_reading(text) is Some <==> (q.cols.open && standing(c.args@[0])
                && read is Some)
            &&& meaning::kql_reading(text) is Some ==> forall|w: World|
                #![trigger crate::kuery::asked_of(w, Reader::Elasticsearch, q.cols.ecs, q.row)]
                one_run(q, w) ==> meaning::kql_holds(q, meaning::kql_reading(text)->0)
                    == crate::kuery::found_by(
                    crate::kuery::asked_of(w, Reader::Elasticsearch, q.cols.ecs, q.row),
                    read->0,
                )
        } else {
            let dialect = opentide_lucene::Dialect::Esql { lenient: true };
            let read = crate::lucene::tree_of(text, dialect);
            &&& q.cols.open && standing(c.args@[0]) && read is Some
            &&& read is Some ==> forall|w: World|
                #![trigger crate::lucene::asked_of(w, dialect, q.cols.ecs, q.row)]
                one_run(q, w) ==> meaning::lucene_holds(q.env, q.row, text)
                    == crate::lucene::found_by(
                    crate::lucene::asked_of(w, dialect, q.cols.ecs, q.row),
                    read->0,
                )
        },
        None => true,
    }
}


/// `KQL` of a text that stands by itself, where the columns are open, is the
/// predicate that Kibana's KQL says for the text.
pub(super) proof fn lemma_kql_gives(
    l: Lower<'_>,
    r: Val,
    p: Predicate,
    args: Seq<Expr>,
    stands: Stands,
    ecs: bool,
    text: Text,
)
    requires
        args.len() == 1,
        args[0].says matches Says::Text(Some(s)) && s@ == text,
        standing(args[0]),
        l.env.open,
        ecs == l.env.ecs,
        crate::kuery::tree_of(text, Reader::Elasticsearch) is Some,
        forall|w: World, at: Scope|
            #![trigger may_be(w, p, at, only(as_known(crate::kuery::found_by(crate::kuery::asked_of(w, Reader::Elasticsearch, ecs, at.row), crate::kuery::tree_of(text, Reader::Elasticsearch)->0))))]
            admits(w.module, w.env) ==> may_be(
                w,
                p,
                at,
                only(
                    as_known(
                        crate::kuery::found_by(
                            crate::kuery::asked_of(w, Reader::Elasticsearch, ecs, at.row),
                            crate::kuery::tree_of(text, Reader::Elasticsearch)->0,
                        ),
                    ),
                ),
            ),
        r.ty == Ty::Bool,
        r.one,
        plainly(r.term.formal()),
        opentide_semantics::canonical::get(r.term.formal(), "const"@) is None,
        forall|x: opentide_semantics::module::Term| #[trigger]
            says_term(r.term.formal(), x) ==> (x matches opentide_semantics::module::Term::Bool(q) && says(
                p.formal(),
                *q,
            )),
    ensures
        gives_call(l, r, "kql"@, args, stands),
{
    assert forall|of: Expr| #[trigger] calls(of, "kql"@, args) implies gives_expr(l, r, of, stands) by {
        let c = match of.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        let cols = cols_of(l.env);
        reveal_strlit("kql");
        reveal_strlit("qstr");
        reveal_strlit("match");
        reveal_strlit("match_phrase");
        if l.aggs is None && typed(cols, of) {
            lemma_match_shape(cols, r, of, c);
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
            fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(q, stands, of) implies {
            &&& stays_worth(w, r.term, at, meaning::value(q, of))
            &&& r.one ==> !(meaning::value(q, of) is List)
        } by {
            reveal_with_fuel(everywhere, 1);
            assert(super::fits::agrees_call(q, of));
            assert(agrees_held(q, c));
            lemma_full_text(q, of, c);
            reveal(meaning::full_text);
            assert(meaning::written(c, 0) == Some(args[0]));
            assert(meaning::written_text(c, 0) == Some(text));
            assert(!meaning::has_options(c)) by {
                assert forall|i: int| 0 <= i < c.args@.len() implies !((
                #[trigger] c.args@[i]).says is Options) by {
                    assert(i == 0);
                }
            }
            assert(q.cols.open == l.env.open);
            assert(q.cols.ecs == ecs);
            assert(meaning::kql_reading(text) is Some);
            assert(one_run(q, w));
            let b = meaning::kql_holds(q, meaning::kql_reading(text)->0);
            assert(b == crate::kuery::found_by(
                crate::kuery::asked_of(w, Reader::Elasticsearch, ecs, q.row),
                crate::kuery::tree_of(text, Reader::Elasticsearch)->0,
            ));
            assert forall|here: Scope| #[trigger] elsewhere(here, at) implies may_be(
                w,
                p,
                here,
                only(meaning::said(b)),
            ) by {
                assert(admits(w.module, w.env));
                assert(here.row == q.row);
                assert(may_be(
                    w,
                    p,
                    here,
                    only(
                        as_known(
                            crate::kuery::found_by(
                                crate::kuery::asked_of(w, Reader::Elasticsearch, ecs, here.row),
                                crate::kuery::tree_of(text, Reader::Elasticsearch)->0,
                            ),
                        ),
                    ),
                ));
                assert(as_known(b) == meaning::said(b));
            }
            assert(stays_truth(w, p, at, meaning::said(b)));
            lemma_as_value(w, p, r.term, at, meaning::said(b));
            assert(meaning::value(q, of) == meaning::as_value(meaning::said(b)));
        }
    }
}

/// `QSTR` of a text that stands by itself, where the columns are open, is the
/// predicate that Lucene's query string says for the text.
pub(super) proof fn lemma_qstr_gives(
    l: Lower<'_>,
    r: Val,
    p: Predicate,
    args: Seq<Expr>,
    stands: Stands,
    ecs: bool,
    text: Text,
)
    requires
        args.len() == 1,
        args[0].says matches Says::Text(Some(s)) && s@ == text,
        standing(args[0]),
        l.env.open,
        ecs == l.env.ecs,
        crate::lucene::tree_of(text, opentide_lucene::Dialect::Esql { lenient: true }) is Some,
        forall|w: World, at: Scope|
            #![trigger may_be(w, p, at, only(as_known(crate::lucene::found_by(crate::lucene::asked_of(w, opentide_lucene::Dialect::Esql { lenient: true }, ecs, at.row), crate::lucene::tree_of(text, opentide_lucene::Dialect::Esql { lenient: true })->0))))]
            admits(w.module, w.env) ==> may_be(
                w,
                p,
                at,
                only(
                    as_known(
                        crate::lucene::found_by(
                            crate::lucene::asked_of(w, opentide_lucene::Dialect::Esql { lenient: true }, ecs, at.row),
                            crate::lucene::tree_of(text, opentide_lucene::Dialect::Esql { lenient: true })->0,
                        ),
                    ),
                ),
            ),
        r.ty == Ty::Bool,
        r.one,
        plainly(r.term.formal()),
        opentide_semantics::canonical::get(r.term.formal(), "const"@) is None,
        forall|x: opentide_semantics::module::Term| #[trigger]
            says_term(r.term.formal(), x) ==> (x matches opentide_semantics::module::Term::Bool(q) && says(
                p.formal(),
                *q,
            )),
    ensures
        gives_call(l, r, "qstr"@, args, stands),
{
    assert forall|of: Expr| #[trigger] calls(of, "qstr"@, args) implies gives_expr(l, r, of, stands) by {
        let c = match of.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        let cols = cols_of(l.env);
        reveal_strlit("kql");
        reveal_strlit("qstr");
        reveal_strlit("match");
        reveal_strlit("match_phrase");
        if l.aggs is None && typed(cols, of) {
            lemma_match_shape(cols, r, of, c);
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
            fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(q, stands, of) implies {
            &&& stays_worth(w, r.term, at, meaning::value(q, of))
            &&& r.one ==> !(meaning::value(q, of) is List)
        } by {
            reveal_with_fuel(everywhere, 1);
            assert(super::fits::agrees_call(q, of));
            assert(agrees_held(q, c));
            lemma_full_text(q, of, c);
            reveal(meaning::full_text);
            assert(meaning::written(c, 0) == Some(args[0]));
            assert(meaning::written_text(c, 0) == Some(text));
            assert(!meaning::has_options(c)) by {
                assert forall|i: int| 0 <= i < c.args@.len() implies !((
                #[trigger] c.args@[i]).says is Options) by {
                    assert(i == 0);
                }
            }
            assert(q.cols.open == l.env.open);
            assert(q.cols.ecs == ecs);
            assert(true);
            assert(one_run(q, w));
            let b = meaning::lucene_holds(q.env, q.row, text);
            assert(b == crate::lucene::found_by(
                crate::lucene::asked_of(w, opentide_lucene::Dialect::Esql { lenient: true }, ecs, q.row),
                crate::lucene::tree_of(text, opentide_lucene::Dialect::Esql { lenient: true })->0,
            ));
            assert forall|here: Scope| #[trigger] elsewhere(here, at) implies may_be(
                w,
                p,
                here,
                only(meaning::said(b)),
            ) by {
                assert(admits(w.module, w.env));
                assert(here.row == q.row);
                assert(may_be(
                    w,
                    p,
                    here,
                    only(
                        as_known(
                            crate::lucene::found_by(
                                crate::lucene::asked_of(w, opentide_lucene::Dialect::Esql { lenient: true }, ecs, here.row),
                                crate::lucene::tree_of(text, opentide_lucene::Dialect::Esql { lenient: true })->0,
                            ),
                        ),
                    ),
                ));
                assert(as_known(b) == meaning::said(b));
            }
            assert(stays_truth(w, p, at, meaning::said(b)));
            lemma_as_value(w, p, r.term, at, meaning::said(b));
            assert(meaning::value(q, of) == meaning::as_value(meaning::said(b)));
        }
    }
}

} // verus!
